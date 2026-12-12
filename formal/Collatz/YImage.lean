import Collatz.SlopeImage
import Collatz.YStage

/-!
# Three translated slope tests with successively smaller extra deficits
-/

namespace Collatz.Barrier.Strong.Y

open Finset Function Trace
open scoped Classical

abbrev AtTime := Slope.AtTime 121

noncomputable abbrev compression := Slope.compression 181

private theorem upper_base : (1930748/1000000:ℝ) < (2:ℝ)^(94916/100000:ℝ) := by
  have h : (965374/1000000:ℝ) * (2:ℝ)^(1271/25000:ℝ) < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) paced_gain
  have g := mul_lt_mul_of_pos_left h (show (0:ℝ) < 2 by norm_num)
  rw [← mul_assoc, show (2:ℝ)*(965374/1000000) = 1930748/1000000 by norm_num,
    mul_one] at g
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ (2:ℝ)^(1271/25000:ℝ) by positivity)
  rwa [← Real.rpow_add (by norm_num), show (94916/100000:ℝ)+1271/25000 = 1 by norm_num,
    Real.rpow_one]

private theorem lower_base : (2:ℝ)^(94915/100000:ℝ) ≤ (1930748/1000000:ℝ) := by
  let v : ℝ := 965374/1000000
  have hv : 0 < v := by unfold v; norm_num
  have h₁ : (98842/100000:ℝ) ≤ v^20*2 := by unfold v; norm_num
  have h₂ : (233/1000:ℝ) ≤ (98842/100000:ℝ)^125 := by norm_num
  have h₃ : (1:ℝ) ≤ (233/1000:ℝ)^8*2^17 := by norm_num
  have h₄ : (1:ℝ) ≤ ((v^20*2)^125)^8 * 2^17 := h₃.trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num)
      (h₂.trans (pow_le_pow_left₀ (by norm_num) h₁ _)) _) (by positivity))
  apply le_of_pow_le_pow_left₀ (by decide : 20000 ≠ (0:ℕ)) (by norm_num)
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    show 94915/100000 * (20000:ℕ) = ((18983:ℕ):ℝ) by norm_num, Real.rpow_natCast,
    show (1930748/1000000:ℝ) = 2*v by unfold v; norm_num]
  calc
    _ = (2:ℝ)^18983 * 1 := by rw [mul_one]
    _ ≤ (2:ℝ)^18983 * (((v^20*2)^125)^8 * 2^17) :=
      mul_le_mul_of_nonneg_left h₄ (by positivity)
    _ = _ := by
      rw [← pow_mul, mul_pow, ← pow_mul v, mul_pow, mul_comm (v^_),
        mul_right_comm _ (v^_), ← pow_add, ← mul_assoc, ← pow_add]

private theorem schedule :
    Slope.Schedule 12100 121 131 181 500 70 (965374/1000000) (94916/100000) where
  length := by decide
  limit := le_rfl
  units := by decide
  step := by intros; omega
  cut := by intros; omega
  cap := by intros; omega
  half := by norm_num
  upper := by convert upper_base.le using 1; norm_num
  rate := priced

/-- Five binary rounds and three slope tests. -/
theorem image_rate : AtTime 998 (1930748/1000000) := by
  have start := Slope.start 121 5 (by decide) (950219/1000000) (by norm_num)
  have h₁ := schedule.next (d := 455) (a' := 949616/1000000) start (by norm_num)
    (by norm_num) (by decide) (by norm_num) (by norm_num [Slope.compression])
  have h₂ := schedule.next (d := 145) (a' := 949307/1000000) h₁ (by norm_num)
    (by norm_num) (by decide) (by norm_num) (by norm_num [Slope.compression])
  apply schedule.step_at (d := 0) h₂ (by norm_num) (by norm_num) (by decide) (by norm_num)
  exact (Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
    (by norm_num [Slope.compression])).trans_le lower_base

theorem images :
    ∃ K : ℝ, 0 < K ∧ ∀ k s t : ℕ, 998*k ≤ 121*t →
      ((jointImage t s k).card:ℝ) ≤ K*(1930748/1000000:ℝ)^k := image_rate

theorem image_exponent : (1930748/1000000:ℝ) < (2:ℝ)^(94916/100000:ℝ) := upper_base

theorem image_min : (2:ℝ)^(94915/100000:ℝ) ≤ (1930748/1000000:ℝ) := lower_base

end Collatz.Barrier.Strong.Y
