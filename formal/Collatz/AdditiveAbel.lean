import Collatz.MeanLimit
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Analysis.Complex.Norm

/-!
# Cancellation near the constant frequency

The uniform mean controls every centered partial sum on the scale of
the full interval. Discrete summation by parts then handles powers of a
unit complex number whose total variation stays bounded.
-/

namespace Collatz.Additive

open Mean Passage Filter Topology Finset

/-- A bound for the weighted sum from a common bound for every prefix.
The variation of the weights is at most `N * ‖1 - z‖`. -/
theorem abel_norm (N : ℕ) (g : ℕ → ℂ) (z : ℂ) (hz : ‖z‖ = 1)
    {L : ℝ} (hp : ∀ k ≤ N, ‖∑ i ∈ range k, g i‖ ≤ L) :
    ‖∑ i ∈ range N, g i * z^i‖ ≤ (1 + (N:ℝ) * ‖1 - z‖) * L := by
  have hL := (norm_nonneg _).trans (hp N le_rfl)
  have hb := sum_range_by_parts' g (fun i => z^i) N
  simp only [smul_eq_mul] at hb
  rw [hb]
  apply (norm_sub_le _ _).trans
  rw [norm_mul, norm_pow, hz, one_pow, mul_one]
  calc
    _ ≤ L + ∑ _i ∈ range (N-1), L * ‖1-z‖ := by
      apply add_le_add (hp N le_rfl)
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro i hi
      have hi' := mem_range.mp hi
      rw [norm_mul, pow_succ, ← mul_sub_one, norm_mul, norm_pow, hz, one_pow, one_mul,
        norm_sub_rev z 1]
      exact mul_le_mul_of_nonneg_right (hp (i+1) (by omega)) (norm_nonneg _)
    _ ≤ L + (N:ℝ) * (L * ‖1-z‖) := by
      rw [sum_const, card_range, nsmul_eq_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Nat.sub_le N 1)) (mul_nonneg hL (norm_nonneg _)))
    _ = _ := by ring

/-- The centered sums are uniformly small compared with the ambient
length. This also covers the short prefixes before convergence begins. -/
theorem uniform_prefix (B : ℕ) (δ : ℝ) (hd : 0 < δ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ f : ℕ → ℝ, Label B f → ∀ μ : ℝ,
      Tendsto (fun n => avg n f) atTop (𝓝 μ) → ∀ k ≤ N,
      ‖∑ i ∈ range k, ((f i - μ : ℝ) : ℂ)‖ ≤ δ * N := by
  obtain ⟨M,hM⟩ := uniform_mean B δ hd
  obtain ⟨N₀,h₀⟩ := exists_nat_gt ((M:ℝ) / δ)
  refine ⟨N₀, ?_⟩
  intro N hN f hf μ hμ k hk
  have hs : (∑ i ∈ range k, (f i - μ)) = (avg k f - μ) * k := by
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, sub_mul, mul_comm μ]
    by_cases hz : k = 0
    · simp [hz]
    unfold avg
    rw [div_mul_cancel₀ _ (by exact_mod_cast hz : (k:ℝ) ≠ 0)]
  rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs, hs, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg k : 0 ≤ (k:ℝ))]
  by_cases h : M ≤ k
  · exact mul_le_mul (hM k h f hf μ hμ) (Nat.cast_le.mpr hk) (by positivity) hd.le
  have h₁ : 0 ≤ μ := ge_of_tendsto hμ (.of_forall fun n => (hf.avg n).1)
  have h₂ : μ ≤ 1 := le_of_tendsto hμ (.of_forall fun n => (hf.avg n).2)
  have hu : |avg k f - μ| ≤ 1 := by
    obtain ⟨hl,hu⟩ := hf.avg k
    rw [abs_le]
    constructor <;> linarith
  calc
    _ ≤ 1 * (k:ℝ) := mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg k)
    _ ≤ M := by rw [one_mul]; exact Nat.cast_le.mpr (by omega)
    _ ≤ δ * N := by
      rw [mul_comm, ← div_le_iff₀ hd]
      exact h₀.le.trans (Nat.cast_le.mpr hN)

/-- Uniform cancellation when a unit frequency lies within `D/N` of one. -/
theorem slow (B : ℕ) (D ε : ℝ) (hd : 0 < D) (he : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ f : ℕ → ℝ, Label B f → ∀ μ : ℝ,
      Tendsto (fun n => avg n f) atTop (𝓝 μ) → ∀ z : ℂ, ‖z‖ = 1 →
      (N:ℝ) * ‖1-z‖ ≤ D →
      ‖∑ n ∈ range N, ((f n - μ : ℝ):ℂ) * z^n‖ ≤ ε * N := by
  obtain ⟨N₀,h₀⟩ := uniform_prefix B (ε/(1+D)) (by positivity)
  refine ⟨N₀, ?_⟩
  intro N hN f hf μ hμ z hz hd'
  apply (abel_norm N _ z hz (h₀ N hN f hf μ hμ)).trans
  calc
    _ ≤ (1+D) * (ε/(1+D) * N) :=
      mul_le_mul_of_nonneg_right (add_le_add le_rfl hd') (by positivity)
    _ = ε * N := by
      rw [← mul_assoc, mul_div_cancel₀ _ (by positivity : 1+D ≠ 0)]

end Collatz.Additive
