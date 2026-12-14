import Collatz.FirstMerge
import Collatz.UniformSparsity

/-!
# Three starts on a whole binary interval

If the labels are still pairwise different at ordinary time 2k,
the corresponding word of length k must be live. The test counts
all binary words of the same length, with no trajectory oracle.
-/
namespace Collatz

def Lane.atClock (x : Lane) (t i : Nat) := steps (t-x.q) (x.f i)

theorem Lane.atClock_read (x : Lane) (t : Nat) (ht : x.q<t) (e i : Nat) :
    x.atClock (t+1) (2*i+e) = (x.next e).atClock t i := by
  have h := x.stride.parity e i
  simp only [atClock,next,bit]
  rcases Nat.mod_two_eq_zero_or_one (x.f e) with he|he
  · rw [he,show t+1-x.q=1+(t-(x.q+0)) by omega,steps_add,
      (short_even (h.trans he)).2]
  · rw [he,show t+1-x.q=2+(t-(x.q+1)) by omega,steps_add,
      (short_odd (by omega : x.f (2*i+e)%2≠0)).2]

def Apart (x y z : Nat) : Prop := x≠y ∧ y≠z ∧ z≠x

def Trio.apart (u : Trio) (t i : Nat) :=
  Apart (u.x.atClock t i) (u.y.atClock t i) (u.z.atClock t i)

theorem Paired.clock {s : Offset} {x y : Lane} (h : Paired s x y)
    {t i : Nat} (he : x.atClock t i≠y.atClock t i) : s≠Collatz.merged := by
  intro e
  subst s
  obtain ⟨h₁,h₂⟩ := h.merged i
  exact he (by rw [Lane.atClock,Lane.atClock,h₁,h₂])

theorem Trio.apart_live {u : Trio} {t i : Nat} (h : u.apart t i) : u.Live :=
  ⟨u.xy.clock h.1,u.yz.clock h.2.1,u.zx.clock h.2.2⟩

theorem Trio.apart_count (u : Trio) (k t : Nat)
    (hx : u.x.q+2*k≤t) (hy : u.y.q+2*k≤t) (hz : u.z.q+2*k≤t) :
    tally (u.apart t) 0 (2^k) ≤ u.leaves k := by
  induction k generalizing u t with
  | zero =>
    rw [Nat.pow_zero,tally_one,leaves]
    by_cases h : u.apart t 0
    · rw [ite_eq_left h,ite_eq_left (apart_live h)]; exact Nat.le_refl _
    · rw [ite_eq_right h]; omega
  | succ k ih =>
    cases t with
    | zero => omega
    | succ t =>
      have he (e : Nat) : (fun i => u.apart (t+1) (2*i+e))=(u.next e).apart t := by
        funext i
        rw [apart,u.x.atClock_read t (by omega),u.y.atClock_read t (by omega),
          u.z.atClock_read t (by omega)]
        rfl
      have bound (e : Nat) :
          tally ((u.next e).apart t) 0 (2^k) ≤ (u.next e).leaves k := by
        apply ih <;> simp only [next,Lane.next,Lane.bit] <;> omega
      rw [Nat.pow_succ',tally_split,he 0,he 1,leaves]
      exact Nat.add_le_add (bound 0) (bound 1)

def shiftLane (a d : Nat) : Lane :=
  ⟨fun i => i+a+d,0,⟨a+d,1,by decide,by intro i; dsimp only; omega⟩⟩

def startTrio (a d e : Nat) : Trio where
  x := shiftLane a 0
  y := shiftLane a d
  z := shiftLane a e
  a := ⟨0,d⟩
  b := ⟨0,(e:Int)-d⟩
  c := ⟨0,-(e:Int)⟩
  xy := .inl ⟨rfl,by intro i; simp [Offset.relates,shiftLane]⟩
  yz := .inl ⟨rfl,by intro i; simp [Offset.relates,shiftLane]; omega⟩
  zx := .inl ⟨rfl,by intro i; simp [Offset.relates,shiftLane]; omega⟩

def ThreeLabels (t d e n : Nat) :=
  Apart (steps t n) (steps t (n+d)) (steps t (n+e))

theorem three_labels_le (a d e k t : Nat) (ht : 2*k≤t) :
    tally (ThreeLabels t d e) a (2^k) ≤ (startTrio a d e).leaves k := by
  have he : (startTrio a d e).apart t = fun i => ThreeLabels t d e (i+a) := by
    funext i
    simp [Trio.apart,startTrio,shiftLane,Lane.atClock,ThreeLabels]
  have h := (startTrio a d e).apart_count k t (by simpa [startTrio,shiftLane])
    (by simpa [startTrio,shiftLane]) (by simpa [startTrio,shiftLane])
  rwa [he,tally_shift,Nat.zero_add] at h

/-- The bound holds in every interval of length 2^k, uniformly
in the left endpoint and the ordinary deadline t≥2k. -/
theorem three_labels_bound (d e : Nat) :
    ∃ C : Nat, ∀ a k t : Nat, 2*k≤t →
      (k+1)*tally (ThreeLabels t d e) a (2^k) ≤ 2^k*C := by
  obtain ⟨J,hj⟩ := merger_budget
  refine ⟨(startTrio 0 d e).bound J,fun a k t ht => ?_⟩
  apply Nat.le_trans (Nat.mul_le_mul_left _ (three_labels_le _ _ _ _ _ ht))
  apply Nat.le_trans (Trio.leaves_cost _ _)
  exact Trio.first_merge hj (startTrio a d e) k

end Collatz
