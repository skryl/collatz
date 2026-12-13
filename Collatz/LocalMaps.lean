import Collatz.Orientation

/-!
# Affine descriptions of finite neighborhoods

Use the ordinary forward step and the two possible inverse steps as
coordinates. An unavailable odd inverse gives zero, and all operations
fix zero. Waiting pads shorter words to a common length. The coordinates
are a proof device only. The resulting isomorphisms forget them.
-/
namespace Collatz

inductive Move where
  | stay | forward | even | odd

def Move.eval : Move → Nat → Nat
  | .stay, x => x
  | .forward, x => step x
  | .even, x => 2*x
  | .odd, x => if x%6=4 then x/3 else 0

theorem Move.affine (p : Move) (x : Nat) :
    ∃ a : Nat, ∀ k, p.eval (x+6*k) = p.eval x + a*k := by
  cases p with
  | stay => exact ⟨6,fun _ => rfl⟩
  | even => exact ⟨12,by intro k; simp only [eval]; omega⟩
  | odd =>
    by_cases h : x%6=4
    · exact ⟨2,by intro k; simp only [eval,show (x+6*k)%6=4 by omega,h,ite_true]; omega⟩
    · exact ⟨0,by intro k; simp [eval,h]⟩
  | forward =>
    rcases Nat.mod_two_eq_zero_or_one x with h|h
    · exact ⟨3,by intro k; simp only [eval,step,show (x+6*k)%2=0 by omega,h,ite_true]; omega⟩
    · exact ⟨18,by intro k; simp [eval,step,h,show (x+6*k)%2=1 by omega]; omega⟩

theorem Move.bound (p : Move) (x : Nat) : p.eval x ≤ 4*x := by
  cases p <;> simp only [eval,step] <;> first | omega | split <;> omega

inductive LocalWord : Nat → Type where
  | nil : LocalWord 0
  | add {d : Nat} (w : LocalWord d) (p : Move) : LocalWord (d+1)

def LocalWord.run : {d : Nat} → LocalWord d → Nat → Nat
  | _, .nil, x => x
  | _, .add w p, x => p.eval (w.run x)

theorem LocalWord.bound {d : Nat} (w : LocalWord d) (x : Nat) : w.run x ≤ 4^d*x := by
  induction w with
  | nil => simp [run]
  | add w p ih =>
    rw [run,Nat.pow_succ',Nat.mul_assoc]
    exact Nat.le_trans (p.bound _) (Nat.mul_le_mul_left _ ih)

/-- The same progression works for every word of the given depth. -/
theorem LocalWord.affine {d : Nat} (w : LocalWord d) (r : Nat) :
    ∃ a : Nat, ∀ k, w.run (r+6^d*k) = w.run r + a*k := by
  induction w with
  | nil => exact ⟨1,by simp [run]⟩
  | add w p ih =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := p.affine (w.run r)
    refine ⟨b*a,?_⟩
    intro k
    rw [run,Nat.pow_succ,Nat.mul_assoc,ha,Nat.mul_left_comm a,hb,Nat.mul_assoc,run]

/-- Correspondence of addresses in the two rooted neighborhoods. -/
def Chart (d x y u v : Nat) : Prop :=
  ∃ w : LocalWord d, w.run x=u ∧ w.run y=v

theorem Chart.symm {d x y u v : Nat} (h : Chart d x y u v) : Chart d y x v u := by
  obtain ⟨w,hx,hy⟩ := h
  exact ⟨w,hy,hx⟩

theorem Chart.move {d x y u v : Nat} (h : Chart d x y u v) (p : Move) :
    Chart (d+1) x y (p.eval u) (p.eval v) := by
  obtain ⟨w,rfl,rfl⟩ := h
  exact ⟨w.add p,rfl,rfl⟩

theorem Chart.grow {d D x y u v : Nat} (h : Chart d x y u v) (hd : d ≤ D) :
    Chart D x y u v := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hd
  clear hd
  induction j with
  | zero => exact h
  | succ _ ih => exact ih.move .stay

theorem chart_root (d x y : Nat) : Chart d x y x y :=
  Chart.grow (d := 0) ⟨.nil,rfl,rfl⟩ (Nat.zero_le _)

/-- All failures of partial inverse operations, and all equalities of
endpoints, match. In particular this keeps cycle identifications. -/
def Matching (d x y : Nat) : Prop :=
  (∀ u v, Chart d x y u v → (0<u ↔ 0<v)) ∧
  ∀ u v a b, Chart d x y u v → Chart d x y a b → (u=a ↔ v=b)

def LocalBound (d : Nat) : Nat := 6^d * (4^d * 6^d)

private theorem eventual_equal {u v a b i : Nat} (hu : u<i) (hv : v<i) :
    u+a*i=v+b*i ↔ u=v ∧ a=b := by
  constructor
  · intro he
    rcases Nat.lt_trichotomy a b with h|h|h
    · have hh := Nat.mul_le_mul_right i (show a+1 ≤ b by omega)
      rw [Nat.succ_mul] at hh
      omega
    · subst b; exact ⟨Nat.add_right_cancel he,rfl⟩
    · have hh := Nat.mul_le_mul_right i (show b+1 ≤ a by omega)
      rw [Nat.succ_mul] at hh
      omega
  · rintro ⟨rfl,rfl⟩; rfl

private theorem stable_region {d r i j : Nat} (hr : r < 6^d)
    (hi : 4^d * 6^d ≤ i) (hj : 4^d * 6^d ≤ j) : Matching d (r+6^d*i) (r+6^d*j) := by
  have bound (w : LocalWord d) : w.run r < 4^d * 6^d :=
    Nat.lt_of_le_of_lt (w.bound _) (Nat.mul_lt_mul_of_pos_left hr (Nat.pow_pos (by decide)))
  constructor
  · rintro _ _ ⟨w,rfl,rfl⟩
    obtain ⟨a,H⟩ := w.affine r
    rw [H,H]
    have hi' := Nat.lt_of_lt_of_le (bound w) hi
    have hj' := Nat.lt_of_lt_of_le (bound w) hj
    by_cases h : a=0
    · simp [h]
    have := Nat.mul_pos (by omega : 0<a) (by omega : 0<i)
    have := Nat.mul_pos (by omega : 0<a) (by omega : 0<j)
    omega
  · rintro _ _ _ _ ⟨w,rfl,rfl⟩ ⟨v,rfl,rfl⟩
    obtain ⟨a,H⟩ := w.affine r
    obtain ⟨b,G⟩ := v.affine r
    rw [H,H,G,G,eventual_equal (Nat.lt_of_lt_of_le (bound w) hi)
      (Nat.lt_of_lt_of_le (bound v) hi),eventual_equal (Nat.lt_of_lt_of_le (bound w) hj)
      (Nat.lt_of_lt_of_le (bound v) hj)]

theorem matching_of_mod {d x y : Nat} (hx : LocalBound d ≤ x) (hy : LocalBound d ≤ y)
    (he : x%6^d=y%6^d) : Matching d x y := by
  have hp : 0 < 6^d := Nat.pow_pos (by decide)
  have lo {n : Nat} (hn : LocalBound d ≤ n) : 4^d * 6^d ≤ n/6^d :=
    (Nat.le_div_iff_mul_le hp).mpr (by rw [Nat.mul_comm]; exact hn)
  have h := stable_region (Nat.mod_lt x hp) (lo hx) (lo hy)
  rwa [Nat.mod_add_div,he,Nat.mod_add_div] at h

theorem Matching.symm {d x y : Nat} (h : Matching d x y) : Matching d y x :=
  ⟨fun _ _ hu => (h.1 _ _ hu.symm).symm,
    fun _ _ _ _ hu hv => (h.2 _ _ _ _ hu.symm hv.symm).symm⟩

theorem Matching.restrict {d D x y : Nat} (h : Matching D x y) (hd : d ≤ D) :
    Matching d x y :=
  ⟨fun _ _ hu => h.1 _ _ (hu.grow hd),
    fun _ _ _ _ hu hv => h.2 _ _ _ _ (hu.grow hd) (hv.grow hd)⟩

end Collatz
