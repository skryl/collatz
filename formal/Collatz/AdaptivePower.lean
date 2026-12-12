import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A rational witness for the exponent 0.050044
-/

namespace Collatz.Adaptive

/-- Exponent 12511/250000, proved by three small integer comparisons. -/
theorem gain : (9659067/10000000:ℝ) * (2:ℝ)^(12511/250000:ℝ) < 1 := by
  let v : ℝ := 9659067/10000000
  have hp : 0 < v := by unfold v; norm_num
  have h₁ : v^20 * 2 ≤ 999387/1000000 := by unfold v; norm_num
  have h₂ : (999387/1000000:ℝ)^125 ≤ 92625/100000 := by norm_num
  have h₃ : (92625/100000:ℝ)^100 * 2^11 < 1 := by norm_num
  apply lt_of_pow_lt_pow_left₀ 250000 (by norm_num)
  rw [mul_pow, one_pow, ← Real.rpow_natCast ((2:ℝ)^(12511/250000:ℝ)),
    ← Real.rpow_mul (by norm_num)]
  rw [show (12511/250000:ℝ) * (250000:ℕ) = (12511:ℕ) by norm_num, Real.rpow_natCast]
  calc
    _ = ((v^20 * 2)^125)^100 * 2^11 := by
      rw [← pow_mul, mul_pow, ← pow_mul, mul_assoc, ← pow_add]
    _ ≤ (92625/100000:ℝ)^100 * 2^11 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        ((pow_le_pow_left₀ (by positivity) h₁ _).trans h₂) _) (by norm_num)
    _ < _ := h₃

end Collatz.Adaptive
