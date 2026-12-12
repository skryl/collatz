import Collatz.BarrierPassFast
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Exponent comparisons for short barrier transfer
-/

namespace Collatz.Barrier.Fast

theorem stage_lower (R : ℕ) :
    (9658895/10000000:ℝ)^R ≤ (9659067/10000000:ℝ)^stage R := by
  let a : ℝ := 9659067/10000000
  let b : ℝ := 9658895/10000000
  let c : ℝ := 10006947/10000000
  have ha : 0 < a := by unfold a; norm_num
  have hb : 0 < b := by unfold b; norm_num
  have hc : 0 < c := by unfold c; norm_num
  have h₁ : c*b^39 ≤ a^39 := by unfold a b c; norm_num
  have h₂ : 1 ≤ c^50 * a := by unfold a c; norm_num
  have h₃ : b^1950 ≤ a^1951 := by
    calc
      _ ≤ (c^50 * a) * b^1950 := le_mul_of_one_le_left (by positivity) h₂
      _ = (c*b^39)^50 * a := by rw [mul_pow, ← pow_mul, mul_right_comm]
      _ ≤ (a^39)^50 * a := by gcongr
      _ = _ := by rw [← pow_mul]; exact (pow_succ _ _).symm
  apply le_of_pow_le_pow_left₀ (by decide : 1950 ≠ 0) (by positivity)
  rw [pow_right_comm, ← pow_mul a]
  exact (pow_le_pow_left₀ (by positivity) h₃ R).trans (by
    rw [← pow_mul]
    exact pow_le_pow_of_le_one ha.le (by unfold a; norm_num) (by unfold stage; omega))

private theorem compare_rates :
    (9659067/10000000:ℝ)^1951 ≤ (96588952/100000000:ℝ)^1950 := by
  let a : ℝ := 9659067/10000000
  let b : ℝ := 96588952/100000000
  let c : ℝ := 100069395/100000000
  have ha : 0 < a := by unfold a; norm_num
  have hb : 0 < b := by unfold b; norm_num
  have hc : 0 < c := by unfold c; norm_num
  have h₁ : a^39 ≤ c*b^39 := by unfold a b c; norm_num
  have h₂ : c^50 * a ≤ 1 := by unfold a c; norm_num
  calc
    _ = (a^39)^50 * a := by rw [← pow_mul]; exact pow_succ _ _
    _ ≤ (c*b^39)^50 * a := by gcongr
    _ = c^50 * a * b^1950 := by rw [mul_pow, ← pow_mul, mul_right_comm]
    _ ≤ _ := mul_le_of_le_one_left (by positivity) h₂

theorem stage_compare (R : ℕ) :
    (9659067/10000000:ℝ)^stage R ≤ 2 * (96588952/100000000:ℝ)^R := by
  let a : ℝ := 9659067/10000000
  let b : ℝ := 96588952/100000000
  have ha : 0 < a := by unfold a; norm_num
  have hp : (a^(stage R + 1))^1950 ≤ (b^R)^1950 := by
    rw [← pow_mul, ← pow_mul]
    calc
      _ ≤ a^(1951*R) := pow_le_pow_of_le_one ha.le
        (by unfold a; norm_num) (by unfold stage; omega)
      _ ≤ _ := by rw [pow_mul, mul_comm R, pow_mul]
                  exact pow_le_pow_left₀ (by positivity) compare_rates _
  have h := le_of_pow_le_pow_left₀ (by decide : 1950 ≠ 0) (by positivity : 0 ≤ b^R) hp
  rw [pow_succ] at h
  have hi : 1 ≤ 2*a := by unfold a; norm_num
  change a^stage R ≤ 2*b^R
  nlinarith only [h, mul_le_mul_of_nonneg_left hi (pow_pos ha (stage R)).le]

/-- A rational exponent strictly larger than the binary entropy saving. -/
theorem gain : (96588952/100000000:ℝ) * (2:ℝ)^(500699/10000000:ℝ) < 1 := by
  let v : ℝ := 96588952/100000000
  have hp : 0 < v := by unfold v; norm_num
  have h₁ : v^20 * 2 ≤ 99903126/100000000 := by unfold v; norm_num
  have h₂ : (99903126/100000000:ℝ)^125 ≤ 885901/1000000 := by norm_num
  have h₃ : (885901/1000000:ℝ)^40 * 2^7 ≤ 10061/10000 := by norm_num
  have h₄ : (10061/10000:ℝ)^100 < 2 := by norm_num
  have h₅ : v^100000 * 2^5007 ≤ 10061/10000 := by
    calc
      _ = ((v^20 * 2)^125)^40 * 2^7 := by
        rw [← pow_mul, mul_pow, ← pow_mul, mul_assoc, ← pow_add]
      _ ≤ (885901/1000000:ℝ)^40 * 2^7 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
          ((pow_le_pow_left₀ (by positivity) h₁ _).trans h₂) _) (by norm_num)
      _ ≤ _ := h₃
  apply lt_of_pow_lt_pow_left₀ 10000000 (by norm_num)
  rw [mul_pow,one_pow,← Real.rpow_natCast ((2:ℝ)^(500699/10000000:ℝ)),
    ← Real.rpow_mul (by norm_num)]
  rw [show (500699/10000000:ℝ) * (10000000:ℕ) = (500699:ℕ) by norm_num, Real.rpow_natCast]
  apply lt_of_mul_lt_mul_right _ (by norm_num : (0:ℝ) ≤ 2)
  rw [one_mul,mul_assoc,← pow_succ]
  calc
    _ = (v^100000 * 2^5007)^100 := by rw [mul_pow, ← pow_mul, ← pow_mul]
    _ ≤ (10061/10000:ℝ)^100 := pow_le_pow_left₀ (by positivity) h₅ _
    _ < _ := h₄

end Collatz.Barrier.Fast
