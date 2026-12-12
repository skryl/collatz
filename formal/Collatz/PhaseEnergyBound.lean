import Collatz.PhaseCompare

/-! # Truncating the collision sum by endpoint

At any fixed time, square masses sum exactly to the collision
probability. A uniform atom bound on the removed part bounds the loss.
-/

namespace Collatz.Phase

open Finset

theorem energy_le_one (k N : ℕ) : energy k N ≤ 1 := by
  refine energy_upper zero_le_one ?_
  intro y
  exact div_le_one_of_le₀ (by exact_mod_cast count_le _ N) (by positivity)

theorem mass_sum_le_one (k N : ℕ) (s : Finset ℕ) :
    ∑ y ∈ s, (count (fun n => shortcut^[k] n = y) N : ℝ)/N ≤ 1 :=
  frequency_sum _ _ _

theorem energy_eq_squares (k N : ℕ) (s : Finset ℕ)
    (hs : ∀ n ∈ Icc 1 N, shortcut^[k] n ∈ s) :
    energy k N = ∑ y ∈ s, ((count (fun n => shortcut^[k] n = y) N : ℝ)/N)^2 := by
  simp only [pow_two]
  exact match_sum (shortcut^[k]) (shortcut^[k]) N s hs

theorem energy_truncate {N k B : ℕ} {ε : ℝ} (he : 0 ≤ ε)
    (ht : ∀ y ≥ B, (count (fun n => shortcut^[k] n = y) N : ℝ)/N ≤ ε) :
    |energy k N - ∑ y ∈ range B, ((count (fun n => shortcut^[k] n = y) N : ℝ)/N)^2| ≤ ε := by
  let s := range B ∪ (Icc 1 N).image (shortcut^[k])
  have hs : ∀ n ∈ Icc 1 N, shortcut^[k] n ∈ s :=
    fun n hn => mem_union_right _ (mem_image_of_mem _ hn)
  have hr : range B ⊆ s := subset_union_left
  rw [energy_eq_squares k N s hs, ← sum_sdiff_eq_sub hr, abs_of_nonneg (by positivity)]
  calc
    _ ≤ ∑ y ∈ s \ range B, (count (fun n => shortcut^[k] n = y) N : ℝ)/N * ε := by
      apply sum_le_sum
      intro y hy
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left (ht y (le_of_not_gt (fun hy' =>
        (mem_sdiff.mp hy).2 (mem_range.mpr hy')))) (by positivity)
    _ ≤ ε := by
      rw [← sum_mul]
      exact mul_le_of_le_one_left he (mass_sum_le_one _ _ _)

end Collatz.Phase
