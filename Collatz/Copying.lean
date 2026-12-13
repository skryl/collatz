import Collatz.UniformSparsity
import Collatz.HarmonicChanges

/-!
# A two-color test stable under sparse errors

An approximate copy of an invariant predicate must still have both
colors in each large dyadic cell. If the two children of each index
copy its color except at specified even positions, those positions
cannot have a finite reciprocal sum.
-/
namespace Collatz

open scoped Classical

def CopiesExcept (P E : Nat → Prop) : Prop :=
  ∀ n, ¬ E (2*n) → (P (2*n) ↔ P n) ∧ (P (2*n+1) ↔ P n)

theorem CopiesExcept.compl {P E : Nat → Prop} (h : CopiesExcept P E) :
    CopiesExcept (fun n => ¬ P n) E :=
  fun n hn => ⟨not_congr (h n hn).1,not_congr (h n hn).2⟩

private theorem copy_two {P E : Nat → Prop} (h : CopiesExcept P E) (a : Nat) :
    tally P (2*a) 2 ≤ 2*tally P a 1 + 2*tally E (2*a) 2 := by
  by_cases he : E (2*a)
  · have b := tally_mono E (2*a) (by decide : 1≤2)
    rw [tally_one,ite_eq_left he] at b
    have := tally_le P (2*a) 2
    omega
  · obtain ⟨hl,hr⟩ := h a he
    rw [tally_add P _ 1 1,tally_one,tally_one,tally_one]
    simp only [hl,hr]
    omega

theorem CopiesExcept.count {P E : Nat → Prop} (h : CopiesExcept P E) (a n : Nat) :
    tally P (2*a) (2*n) ≤ 2*tally P a n + 2*tally E (2*a) (2*n) := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    have he := copy_two h (a+n)
    rw [Nat.mul_add] at he
    rw [Nat.mul_succ,tally_add P (2*a) (2*n) 2,tally_add E (2*a) (2*n) 2,tally_add P a n 1]
    omega

theorem CopiesExcept.descend {P E : Nat → Prop} (h : CopiesExcept P E)
    {a : Nat} (ha : ¬ P a) (k : Nat) :
    tally P (2^k*a) (2^k) ≤ 2*dyadicCost E a 1 k := by
  induction k with
  | zero => simp [dyadicCost,tally_one,ha]
  | succ k ih =>
    have := h.count (2^k*a) (2^k)
    rw [dyadicCost,Nat.mul_one,Nat.pow_succ',Nat.mul_assoc]
    omega

def CellDensity (P : Nat → Prop) : Prop :=
  ∃ d : Nat, 0<d ∧ ∀ a : Nat, ∃ N : Nat, ∀ k, N≤k → 2^k ≤ d*tally P (2^k*a) (2^k)

theorem Invariant.cells {S : Nat → Prop} (hs : Invariant S) (hd : LowerDensity S) :
    CellDensity S := invariant_cells hs (sparse_switches hs).sparse hd

theorem CellDensity.transfer {P S : Nat → Prop} (h : CellDensity S)
    (he : UniformlySparse (fun n => S n ∧ ¬ P n)) : CellDensity P := by
  obtain ⟨d,hd,H⟩ := h
  obtain ⟨M,hM⟩ := he (2*d)
  refine ⟨2*d,by omega,fun a => ?_⟩
  obtain ⟨N,hN⟩ := H a
  refine ⟨N+M,fun k hk => ?_⟩
  have hl := hN k (by omega)
  have hu := hM (2^k*a) (2^k) (Nat.le_trans (by omega : M≤k) (Nat.le_of_lt Nat.lt_two_pow_self))
  have hi (n : Nat) (hn : S n) : P n ∨ S n ∧ ¬ P n := by
    by_cases hp : P n
    · exact .inl hp
    · exact .inr ⟨hn,hp⟩
  have hc := Nat.le_trans hl (Nat.mul_le_mul_left d (tally_either hi _ _))
  rw [Nat.mul_add] at hc
  rw [Nat.mul_assoc] at hu ⊢
  omega

theorem CopiesExcept.diverges {P E : Nat → Prop} (h : CopiesExcept P E)
    (hp : CellDensity P) (hn : CellDensity (fun n => ¬ P n)) : ¬ HarmonicFinite E := by
  intro hf
  obtain ⟨d,_,hd⟩ := hp
  obtain ⟨e,_,he⟩ := hn
  have cell (a : Nat) : ∃ N, ∀ k, N≤k → 2^k ≤ ((d+e)*2)*dyadicCost E a 1 k := by
    by_cases ha : P a
    · obtain ⟨N,hN⟩ := he a
      refine ⟨N,fun k hk => ?_⟩
      rw [Nat.mul_assoc (d+e)]
      exact Nat.le_trans (hN _ hk) (Nat.mul_le_mul (Nat.le_add_left _ _)
        (h.compl.descend (a := a) (fun u => u ha) k))
    · obtain ⟨N,hN⟩ := hd a
      refine ⟨N,fun k hk => ?_⟩
      rw [Nat.mul_assoc (d+e)]
      exact Nat.le_trans (hN _ hk) (Nat.mul_le_mul (Nat.le_add_right _ _) (h.descend ha k))
  obtain ⟨m,_,hm⟩ := hf.tails ((d+e)*2)
  obtain ⟨N,hN⟩ := dyadic_cell_sum cell m
  exact Nat.not_lt_of_ge (hN N (Nat.le_refl N)) (hm N)

end Collatz
