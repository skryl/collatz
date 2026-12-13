import Collatz.PairClock
import Collatz.Survival
import Collatz.Variation

/-!
# From binary words to integer intervals

An affine form with odd stride has one even and one odd continuation.
The low bit of the index may exchange the two children. Since we add
both counts, this exchange is harmless.
-/
namespace Collatz

def OddStride (f : Nat → Nat) : Prop :=
  ∃ x m, m%2=1 ∧ ∀ i, f i=x+m*i

theorem OddStride.parity {f : Nat → Nat} (h : OddStride f) (b i : Nat) :
    f (2*i+b)%2=f b%2 := by
  obtain ⟨x,m,_,he⟩ := h
  rw [he,he b,Nat.mul_add,Nat.mul_left_comm m 2]
  omega

theorem OddStride.flip {f : Nat → Nat} (h : OddStride f) :
    f 0%2 + f 1%2=1 := by
  obtain ⟨x,m,hm,he⟩ := h
  rw [he,he 1,Nat.mul_zero,Nat.mul_one]
  omega

theorem OddStride.read {f : Nat → Nat} (h : OddStride f) (b : Nat) :
    OddStride (fun i => short (f (2*i+b))) := by
  obtain ⟨x,m,hm,he⟩ := h
  have hg (i : Nat) : f (2*i+b) = f b + 2*(m*i) := by
    rw [he,he b]
    grind
  by_cases hv : f b%2=0
  · refine ⟨short (f b),m,hm,fun i => ?_⟩
    dsimp only
    rw [hg]
    unfold short
    split <;> omega
  · refine ⟨short (f b),3*m,by omega,fun i => ?_⟩
    dsimp only
    rw [hg,Nat.mul_assoc]
    unfold short
    split <;> omega

theorem tally_split (P : Nat → Prop) (n : Nat) :
    tally P 0 (2*n) = tally (fun i => P (2*i+0)) 0 n + tally (fun i => P (2*i+1)) 0 n := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    rw [Nat.mul_succ,tally_add P 0 (2*n),ih,tally_add P _ 1 1,
      tally_add (fun i => P (2*i+0)) 0 n 1,tally_add (fun i => P (2*i+1)) 0 n 1]
    simp only [tally_one,Nat.zero_add,Nat.add_zero]
    omega

theorem pair_count (t : Nat) (s : Offset) {f g : Nat → Nat} (hf : OddStride f) (hg : OddStride g)
    (h : ∀ i, s.relates (f i) (g i)) :
    tally (fun i => ¬ s.agrees t (f i) (g i)) 0 (2^t) ≤ survivors t s := by
  induction t generalizing s f g with
  | zero =>
    by_cases he : s=merged
    · subst s
      apply Nat.le_of_eq
      rw [survivors_merged]
      apply tally_zero
      intro i _
      have hi := h i
      simp [Offset.relates,Offset.agrees,merged,steps] at hi ⊢
      omega
    · rw [survivors,ite_eq_right he]
      exact tally_le _ _ _
  | succ t ih =>
    have one (b : Nat) :
        tally (fun i => ¬ s.agrees (t+1) (f (2*i+b)) (g (2*i+b))) 0 (2^t) ≤
          survivors t (s.child (f b%2)) := by
      let u := fun i => s.first (f b%2) (f (2*i+b)) (g (2*i+b))
      let v := fun i => s.second (f b%2) (f (2*i+b)) (g (2*i+b))
      have hu : OddStride u ∧ OddStride v := by
        by_cases he : s.turn (f b%2)
        · simp only [u,v,Offset.first,Offset.second,ite_eq_left he]
          exact ⟨hg.read b,hf.read b⟩
        · simp only [u,v,Offset.first,Offset.second,ite_eq_right he]
          exact ⟨hf.read b,hg.read b⟩
      have ha (i : Nat) := s.advance (h (2*i+b)) (hf.parity b i) t
      apply Nat.le_trans _ (ih _ hu.1 hu.2 (fun i => (ha i).1))
      exact tally_subset (fun i he h' => he ((ha i).2 h')) _ _
    rw [Nat.pow_succ',tally_split,survivors]
    apply Nat.le_trans (Nat.add_le_add (one 0) (one 1))
    have := hf.flip
    rcases Nat.mod_two_eq_zero_or_one (f 0) with he|he
    · simp [Offset.child,he,show f 1%2=1 by omega]
    · simp [Offset.child,he,show f 1%2=0 by omega,Nat.add_comm]

/-- A failure to agree at a fixed ordinary time. -/
def Separate (t d n : Nat) : Prop := steps t n ≠ steps t (n+d)

theorem pair_window (t d a : Nat) :
    tally (Separate (2*t) d) a (2^t) ≤ survivors t ⟨0,d⟩ := by
  have hf : OddStride (fun i => a+i) := ⟨a,1,by decide,by simp⟩
  have hg : OddStride (fun i => a+i+d) := ⟨a+d,1,by decide,by intro i; dsimp only; omega⟩
  have he (i : Nat) : Offset.relates ⟨0,d⟩ (a+i) (a+i+d) := by simp [Offset.relates]
  have h := pair_count t _ hf hg he
  have ht (n : Nat) : tally (Separate (2*t) d) a n =
      tally (fun i => Separate (2*t) d (a+i)) 0 n := by
    induction n with
    | zero => simp [tally]
    | succ n ih => rw [tally_add _ _ n 1,tally_add _ 0 n 1,ih,tally_one,tally_one,Nat.zero_add]
  rw [ht]
  exact h

theorem pair_square :
    ∃ C : Nat, ∀ H : Nat, 0<H → ∀ d a,
      H*tally (Separate (2*(H*H)) d) a (2^(H*H)) ≤ 2^(H*H)*(C+d.sqrt) := by
  obtain ⟨C,hC⟩ := survivor_square
  refine ⟨C,fun H hH d a => Nat.le_trans (Nat.mul_le_mul_left H (pair_window _ d a)) ?_⟩
  simpa [Offset.size] using hC H hH ⟨0,d⟩

end Collatz
