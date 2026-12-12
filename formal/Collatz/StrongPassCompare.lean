import Collatz.StrongPassFast
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Exponent comparisons for short barrier transfer
-/

namespace Collatz.Barrier.Strong.Fast

theorem stage_lower (R : ℕ) :
    (9657251/10000000:ℝ)^R ≤ (9659067/10000000:ℝ)^stage R := by
  let a : ℝ := 9659067/10000000
  let b : ℝ := 9657251/10000000
  have ha : 0 < a := by unfold a; norm_num
  have hb : 0 < b := by unfold b; norm_num
  have h₃ : b^185 ≤ a^186 := by unfold a b; norm_num
  apply le_of_pow_le_pow_left₀ (by decide : 185 ≠ 0) (by positivity)
  rw [pow_right_comm, ← pow_mul a]
  exact (pow_le_pow_left₀ (by positivity) h₃ R).trans (by
    rw [← pow_mul]
    exact pow_le_pow_of_le_one ha.le (by unfold a; norm_num) (by unfold stage; omega))

private theorem compare_rates :
    (9659067/10000000:ℝ)^186 ≤ (9657257/10000000:ℝ)^185 := by
  norm_num

theorem stage_compare (R : ℕ) :
    (9659067/10000000:ℝ)^stage R ≤ 2 * (9657257/10000000:ℝ)^R := by
  let a : ℝ := 9659067/10000000
  let b : ℝ := 9657257/10000000
  have ha : 0 < a := by unfold a; norm_num
  have hp : (a^(stage R + 1))^185 ≤ (b^R)^185 := by
    rw [← pow_mul, ← pow_mul]
    calc
      _ ≤ a^(186*R) := pow_le_pow_of_le_one ha.le
        (by unfold a; norm_num) (by unfold stage; omega)
      _ ≤ _ := by rw [pow_mul, mul_comm R, pow_mul]
                  exact pow_le_pow_left₀ (by positivity) compare_rates _
  have h := le_of_pow_le_pow_left₀ (by decide : 185 ≠ 0) (by positivity : 0 ≤ b^R) hp
  rw [pow_succ] at h
  have hi : 1 ≤ 2*a := by unfold a; norm_num
  change a^stage R ≤ 2*b^R
  nlinarith only [h, mul_le_mul_of_nonneg_left hi (pow_pos ha (stage R)).le]

/-- A rational exponent strictly larger than the binary entropy saving. -/
theorem gain : (9657257/10000000:ℝ) * (2:ℝ)^(251573/5000000:ℝ) < 1 := by
  let v : ℝ := 9657257/10000000
  have hp : 0 < v := by unfold v; norm_num
  have h₁ : v^20 * 2 ≤ 99564789/100000000 := by unfold v; norm_num
  have h₂ : (99564789/100000000:ℝ)^125 ≤ 5797253/10000000 := by norm_num
  have h₃ : (5797253/10000000:ℝ)^40 * 2^31 ≤ 72581/100000 := by norm_num
  have h₄ : (72581/100000:ℝ)^50 * 2^23 < 1 := by norm_num
  have h₅ : v^100000 * 2^5031 ≤ 72581/100000 := by
    calc
      _ = ((v^20 * 2)^125)^40 * 2^31 := by
        rw [← pow_mul, mul_pow, ← pow_mul, mul_assoc, ← pow_add]
      _ ≤ (5797253/10000000:ℝ)^40 * 2^31 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
          ((pow_le_pow_left₀ (by positivity) h₁ _).trans h₂) _) (by norm_num)
      _ ≤ _ := h₃
  apply lt_of_pow_lt_pow_left₀ 5000000 (by norm_num)
  rw [mul_pow,one_pow,← Real.rpow_natCast ((2:ℝ)^(251573/5000000:ℝ)),
    ← Real.rpow_mul (by norm_num)]
  rw [show (251573/5000000:ℝ) * (5000000:ℕ) = (251573:ℕ) by norm_num, Real.rpow_natCast]
  calc
    _ = (v^100000 * 2^5031)^50 * 2^23 := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_assoc, ← pow_add]
    _ ≤ (72581/100000:ℝ)^50 * 2^23 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₅ _) (by norm_num)
    _ < _ := h₄

end Collatz.Barrier.Strong.Fast
