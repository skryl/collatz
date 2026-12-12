import Collatz.StrongPassRoute
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Exponent comparisons for short barrier transfer
-/

namespace Collatz.Barrier.Strong

private theorem compare_rates :
    (9659067/10000000:ℝ)^163 ≤ (9657251/10000000:ℝ)^162 := by
  norm_num

theorem lift_compare (R : ℕ) :
    (9659067/10000000:ℝ)^liftRank R ≤ 2 * (9657251/10000000:ℝ)^R := by
  let a : ℝ := 9659067/10000000
  let b : ℝ := 9657251/10000000
  have ha : 0 < a := by unfold a; norm_num
  have hp : (a^(liftRank R + 1))^162 ≤ (b^R)^162 := by
    rw [← pow_mul, ← pow_mul]
    calc
      _ ≤ a^(163*R) := pow_le_pow_of_le_one ha.le
        (by unfold a; norm_num) (by unfold liftRank; omega)
      _ ≤ _ := by rw [pow_mul, mul_comm R, pow_mul]
                  exact pow_le_pow_left₀ (by positivity) compare_rates _
  have h := le_of_pow_le_pow_left₀ (by decide : 162 ≠ 0) (by positivity : 0 ≤ b^R) hp
  rw [pow_succ] at h
  have hi : 1 ≤ 2*a := by unfold a; norm_num
  change a^liftRank R ≤ 2*b^R
  nlinarith only [h, mul_le_mul_of_nonneg_left hi (pow_pos ha (liftRank R)).le]

end Collatz.Barrier.Strong
