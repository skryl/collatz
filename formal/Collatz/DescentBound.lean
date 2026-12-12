import Collatz.DescentSum

/-!
# An explicit finite bound for missed descent

Count all starts from 1 to 2^x avoiding the entire initial interval
through 2^R for the first 128 x shortcut steps, including time zero.
-/

namespace Collatz.Descent

open Finset
open scoped Classical

private theorem missed_succ {R : ℕ} (hR : 8 ≤ R) (x : ℕ) :
    missed (x+1) R ⊆ missed x R ∪ cover (x+1) R := by
  classical
  intro n hn
  obtain ⟨hl, hh⟩ := mem_Icc.mp (mem_filter.mp hn).1
  have h := (mem_filter.mp hn).2
  by_cases he : n ≤ 2^x
  · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_Icc.mpr ⟨hl, he⟩,
      fun i hi => h i (by omega)⟩))
  · exact mem_union.mpr (Or.inr (mem_cover hR (mem_Ioc.mpr ⟨lt_of_not_ge he, hh⟩) h))

private theorem missed_zero (R : ℕ) : missed 0 R = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro n hn
  have h := (mem_filter.mp hn).2 0 (Nat.zero_le _)
  have ht := (mem_Icc.mp (mem_filter.mp hn).1).2
  simp only [Function.iterate_zero_apply, pow_zero] at h ht
  exact h.not_ge (ht.trans (Nat.two_pow_pos R))

private theorem missed_card_aux {R : ℕ} (hR : 8 ≤ R) (x : ℕ) :
    ((missed x R).card : ℝ) ≤
      (128*x+1 : ℝ) * 64 * 2^x * (33 * (R+33 : ℝ) * (969/1000 : ℝ)^R) := by
  induction x with
  | zero =>
    rw [missed_zero, card_empty, Nat.cast_zero]
    positivity
  | succ x ih =>
    apply (Nat.cast_le (α := ℝ) |>.mpr
      ((card_le_card (missed_succ hR x)).trans (card_union_le _ _))).trans
    rw [Nat.cast_add]
    apply (add_le_add ih (cover_card hR (x+1))).trans
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    push_cast
    rw [pow_succ]
    linarith only [show 0 ≤ (2:ℝ)^x by positivity]

/-- The deadline and threshold can be chosen independently. -/
theorem missed_card (x R : ℕ) :
    ((missed x R).card : ℝ) ≤
      2112 * (128*x+1 : ℝ) * (R+33 : ℝ) * (969/1000 : ℝ)^R * 2^x := by
  by_cases hR : 8 ≤ R
  · exact (missed_card_aux hR x).trans (le_of_eq (by ring))
  have hl : ((1:ℝ)/2)^7 ≤ (969/1000 : ℝ)^R :=
    (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num) (by omega : R ≤ 7)).trans
      (pow_le_pow_left₀ (by norm_num) (by norm_num) R)
  have hu : (missed x R).card ≤ 2^x := by
    unfold missed
    exact (card_filter_le _ _).trans (by simp)
  have hu' : ((missed x R).card : ℝ) ≤ (2:ℝ)^x := by exact_mod_cast hu
  apply hu'.trans
  apply le_mul_of_one_le_left (by positivity)
  have hx : (1:ℝ) ≤ 128*x+1 := by linarith [Nat.cast_nonneg (α := ℝ) x]
  have hr : (1:ℝ) ≤ R+33 := by linarith [Nat.cast_nonneg (α := ℝ) R]
  exact le_trans (by norm_num : (1:ℝ) ≤ 2112 * 1 * 1 * ((1:ℝ)/2)^7)
    (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hx (by norm_num)) hr
      (by norm_num) (by positivity)) hl (by norm_num) (by positivity))

end Collatz.Descent
