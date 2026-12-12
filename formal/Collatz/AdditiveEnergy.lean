import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.Norm

/-!
# Finite almost orthogonality

A uniform bound on the off-diagonal scalar products controls the sum of squared
correlations. We use finite sums in the counting measure, without normalization.
-/

namespace Collatz.Additive
open Finset

private theorem norm_star_c (z : ℂ) : ‖star z‖ = ‖z‖ := by
  rw [Complex.star_def, Complex.norm_conj]

private theorem norm_sq_sum (S : Finset ℕ) (U : ℕ → ℂ) :
    ‖∑ i ∈ S, U i * star (U i)‖ = ∑ i ∈ S, ‖U i‖ ^ 2 := by
  simp only [Complex.star_def, Complex.mul_conj, ← Complex.sq_norm]
  change ‖∑ i ∈ S, Complex.ofRealHom (‖U i‖ ^ 2)‖ = _
  rw [← map_sum]
  change ‖((∑ i ∈ S, ‖U i‖ ^ 2 : ℝ) : ℂ)‖ = _
  rw [Complex.norm_real, Real.norm_of_nonneg (sum_nonneg fun i _ => sq_nonneg ‖U i‖)]

/-- The quadratic form of the Gram matrix written in the frequency indices. -/
private theorem expand_sum (S : Finset ℕ) (M : ℕ) (U : ℕ → ℕ → ℂ) (W : ℕ → ℂ) :
    (∑ n ∈ range M, ‖∑ i ∈ S, W i * U i n‖ ^ 2) =
    ‖∑ i ∈ S, ∑ j ∈ S, W i * star (W j) *
      ∑ n ∈ range M, U i n * star (U j n)‖ := by
  rw [← norm_sq_sum (range M) (fun n => ∑ i ∈ S, W i * U i n)]
  congr 1
  simp only [Complex.star_def, map_sum, map_mul, sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun n _ => ?_
  ac_rfl

private theorem gram_entry (S : Finset ℕ) (M : ℕ) (U : ℕ → ℕ → ℂ)
    (hU : ∀ i n, ‖U i n‖ = 1) (W : ℕ → ℂ) (D : ℝ) (hd : 0 ≤ D)
    (hoff : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ‖∑ n ∈ range M, U i n * star (U j n)‖ ≤ D)
    {i j : ℕ} (hi : i ∈ S) (hj : j ∈ S) :
    ‖W i * star (W j) * ∑ n ∈ range M, U i n * star (U j n)‖ ≤
      (if i = j then M * ‖W i‖ ^ 2 else 0) + D * (‖W i‖ * ‖W j‖) := by
  rw [Complex.norm_mul, Complex.norm_mul, norm_star_c]
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl, norm_sq_sum _ (U i)]
    simp only [hU, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
    rw [mul_comm _ (M : ℝ), ← sq]
    exact le_add_of_nonneg_right (mul_nonneg hd (sq_nonneg _))
  · rw [ite_eq_right hij, zero_add, mul_comm D]
    exact mul_le_mul_of_nonneg_left (hoff i hi j hj hij)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))

private theorem gram_bound (S : Finset ℕ) (M : ℕ) (U : ℕ → ℕ → ℂ)
    (hU : ∀ i n, ‖U i n‖ = 1) (W : ℕ → ℂ) (D : ℝ) (hd : 0 ≤ D)
    (hoff : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ‖∑ n ∈ range M, U i n * star (U j n)‖ ≤ D) :
    (∑ n ∈ range M, ‖∑ i ∈ S, W i * U i n‖ ^ 2) ≤
      (M + S.card * D) * ∑ i ∈ S, ‖W i‖ ^ 2 := by
  rw [expand_sum]
  calc
    _ ≤ ∑ i ∈ S, ∑ j ∈ S,
        ((if i = j then (M : ℝ) * ‖W i‖ ^ 2 else 0) + D * (‖W i‖ * ‖W j‖)) :=
      (norm_sum_le ..).trans (sum_le_sum fun _ hi =>
        (norm_sum_le ..).trans (sum_le_sum fun _ hj =>
          gram_entry S M U hU W D hd hoff hi hj))
    _ = M * (∑ i ∈ S, ‖W i‖ ^ 2) + D * (∑ i ∈ S, ‖W i‖)^2 := by
      rw [sq (∑ i ∈ S, ‖W i‖), sum_mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i hi => ?_
      rw [sum_add_distrib, mul_sum, sum_ite_eq_of_mem S i (fun _ => M * ‖W i‖ ^ 2) hi]
    _ ≤ M * (∑ i ∈ S, ‖W i‖ ^ 2) + D * (S.card * ∑ i ∈ S, ‖W i‖ ^ 2) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left sq_sum_le_card_mul_sum_sq hd)
    _ = _ := by rw [add_mul, mul_left_comm D, mul_assoc]

/-- A finite Bessel estimate for any family of unit phases with bounded
off-diagonal correlations. Both the zero-length and empty-family cases are included. -/
theorem energy_family (S : Finset ℕ) (M : ℕ) (U : ℕ → ℕ → ℂ)
    (hU : ∀ i n, ‖U i n‖ = 1) (F : ℕ → ℂ) (hF : ∀ n, ‖F n‖ ≤ 1)
    (D : ℝ) (hd : 0 ≤ D)
    (hoff : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ‖∑ n ∈ range M, U i n * star (U j n)‖ ≤ D) :
    (∑ i ∈ S, ‖∑ n ∈ range M, F n * U i n‖ ^ 2) ≤ (M : ℝ) * (M + S.card * D) := by
  let A := fun i => ∑ n ∈ range M, F n * U i n
  let W := fun i => star (A i)
  let G := fun n => ∑ i ∈ S, W i * U i n
  let E := ∑ i ∈ S, ‖A i‖ ^ 2
  have hE : E = ‖∑ n ∈ range M, F n * G n‖ := by
    rw [show E = _ from (norm_sq_sum S A).symm]
    congr 1
    simp only [G, W, mul_sum]
    rw [sum_comm (s := range M)]
    refine sum_congr rfl fun i _ => ?_
    dsimp only [A]
    rw [sum_mul]
    exact sum_congr rfl fun _ _ => by ac_rfl
  have hG : (∑ n ∈ range M, ‖G n‖ ^ 2) ≤ (M + S.card * D) * E := by
    simpa only [G, W, E, norm_star_c] using gram_bound S M U hU W D hd hoff
  have hM : 0 ≤ (M : ℝ) := Nat.cast_nonneg _
  change E ≤ (M : ℝ) * (M + S.card * D)
  by_cases h : 0 < E
  · apply (mul_le_mul_iff_of_pos_right h).mp
    calc
      E * E ≤ (∑ n ∈ range M, ‖G n‖) ^ 2 := by
        rw [← sq, hE]
        refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le ..).trans ?_) 2
        refine sum_le_sum fun n _ => ?_
        rw [Complex.norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hF _)
      _ ≤ (M : ℝ) * ∑ n ∈ range M, ‖G n‖ ^ 2 := by
        simpa only [card_range] using
          sq_sum_le_card_mul_sum_sq (s := range M) (f := fun n => ‖G n‖)
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hG hM
  · exact (le_of_not_gt h).trans (mul_nonneg hM (add_nonneg hM (mul_nonneg (Nat.cast_nonneg _) hd)))

/-- Near orthogonality of distinct powers of a point on the unit circle. -/
theorem energy (S : Finset ℕ) (M : ℕ) (z : ℂ) (hz : ‖z‖ = 1)
    (F : ℕ → ℂ) (hF : ∀ n, ‖F n‖ ≤ 1) (D : ℝ) (hd : 0 ≤ D)
    (hoff : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      ‖∑ n ∈ range M, (z^i)^n * star ((z^j)^n)‖ ≤ D) :
    (∑ i ∈ S, ‖∑ n ∈ range M, F n * (z^i)^n‖ ^ 2) ≤ (M : ℝ) * (M + S.card * D) :=
  energy_family S M (fun i n => (z^i)^n)
    (fun _ _ => by simp only [Complex.norm_pow, hz, one_pow]) F hF D hd hoff

end Collatz.Additive
