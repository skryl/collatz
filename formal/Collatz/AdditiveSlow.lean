import Collatz.AdditiveAbel
import Collatz.AdditivePrefix

/-!
# Cancellation near one for regular families

Here the centering varies with the label and interval length. The
uniform prefix estimate is exactly the input to summation by parts.
-/

namespace Collatz.Additive

open Finset Passage

/-- The mean of the current interval cancels the small frequencies
uniformly over all members of a regular family. -/
theorem Regular.slow {ι : Type} {f : ι → ℕ → ℝ} (h : Regular f)
    (D ε : ℝ) (hd : 0 < D) (he : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ i : ι, ∀ z : ℂ, ‖z‖ = 1 →
      (N:ℝ) * ‖1-z‖ ≤ D →
      ‖∑ n ∈ range N, ((f i n - avg N (f i) : ℝ):ℂ) * z^n‖ ≤ ε * N := by
  obtain ⟨N₀,h₀⟩ := h.prefix (ε/(1+D)) (by positivity)
  refine ⟨N₀, ?_⟩
  intro N hN i z hz hd'
  have hp (M : ℕ) (hM : M ≤ N) :
      ‖∑ n ∈ range M, ((f i n - avg N (f i) : ℝ) : ℂ)‖ ≤ ε/(1+D) * N := by
    rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs,
      sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    exact h₀ N hN i M hM
  apply (abel_norm N _ z hz hp).trans
  calc
    _ ≤ (1+D) * (ε/(1+D) * N) :=
      mul_le_mul_of_nonneg_right (add_le_add le_rfl hd') (by positivity)
    _ = ε * N := by
      rw [← mul_assoc, mul_div_cancel₀ _ (by positivity : 1+D ≠ 0)]

end Collatz.Additive
