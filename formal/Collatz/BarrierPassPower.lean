import Collatz.BarrierPassRoute
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Exponent comparisons for short barrier transfer
-/

namespace Collatz.Barrier

private theorem compare_rates :
    (9659067/10000000:ℝ)^1751 ≤ (9658895/10000000:ℝ)^1750 := by
  let a : ℝ := 9659067/10000000
  let b : ℝ := 9658895/10000000
  let c : ℝ := 100065000/100000000
  have ha : 0 < a := by unfold a; norm_num
  have hb : 0 < b := by unfold b; norm_num
  have hc : 0 < c := by unfold c; norm_num
  have h₁ : a^35 ≤ c*b^35 := by unfold a b c; norm_num
  have h₂ : c^50 * a ≤ 1 := by unfold a c; norm_num
  calc
    _ = (a^35)^50 * a := by rw [← pow_mul]; exact pow_succ _ _
    _ ≤ (c*b^35)^50 * a := by gcongr
    _ = c^50 * a * b^1750 := by rw [mul_pow, ← pow_mul, mul_right_comm]
    _ ≤ _ := mul_le_of_le_one_left (by positivity) h₂

theorem lift_compare (R : ℕ) :
    (9659067/10000000:ℝ)^liftRank R ≤ 2 * (9658895/10000000:ℝ)^R := by
  let a : ℝ := 9659067/10000000
  let b : ℝ := 9658895/10000000
  have ha : 0 < a := by unfold a; norm_num
  have hp : (a^(liftRank R + 1))^1750 ≤ (b^R)^1750 := by
    rw [← pow_mul, ← pow_mul]
    calc
      _ ≤ a^(1751*R) := pow_le_pow_of_le_one ha.le
        (by unfold a; norm_num) (by unfold liftRank; omega)
      _ ≤ _ := by rw [pow_mul, mul_comm R, pow_mul]
                  exact pow_le_pow_left₀ (by positivity) compare_rates _
  have h := le_of_pow_le_pow_left₀ (by decide : 1750 ≠ 0) (by positivity : 0 ≤ b^R) hp
  rw [pow_succ] at h
  have hi : 1 ≤ 2*a := by unfold a; norm_num
  change a^liftRank R ≤ 2*b^R
  nlinarith only [h, mul_le_mul_of_nonneg_left hi (pow_pos ha (liftRank R)).le]

end Collatz.Barrier
