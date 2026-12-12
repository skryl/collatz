import Collatz.SymRate
import Collatz.SlopeImage
import Collatz.PacedSym

/-!
# The symmetric slide applied to the joint image
-/

namespace Collatz.Barrier.Strong.Sym

open Finset Function Trace
open scoped Classical

private theorem upper_base : (1929796/1000000:ℝ) < (2:ℝ)^(94845/100000:ℝ) := by
  have h : (964898/1000000:ℝ) * (2:ℝ)^(1031/20000:ℝ) < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) paced_gain
  have g := mul_lt_mul_of_pos_left h (show (0:ℝ) < 2 by norm_num)
  rw [← mul_assoc, show (2:ℝ)*(964898/1000000) = 1929796/1000000 by norm_num,
    mul_one] at g
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ (2:ℝ)^(1031/20000:ℝ) by positivity)
  rwa [← Real.rpow_add (by norm_num), show (94845/100000:ℝ)+1031/20000 = 1 by norm_num,
    Real.rpow_one]

private theorem lower_base : (2:ℝ)^(94844/100000:ℝ) ≤ (1929796/1000000:ℝ) := by
  let v : ℝ := 964898/1000000
  have hv : 0 < v := by unfold v; norm_num
  have h₁ : (978719/1000000:ℝ) ≤ v^20*2 := by unfold v; norm_num
  have h₂ : (67959/1000000:ℝ) ≤ (978719/1000000:ℝ)^125 := by norm_num
  have h₃ : (1:ℝ) ≤ (67959/1000000:ℝ)^40*2^156 := by norm_num
  have h₄ : (1:ℝ) ≤ ((v^20*2)^125)^40 * 2^156 := h₃.trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num)
      (h₂.trans (pow_le_pow_left₀ (by norm_num) h₁ _)) _) (by positivity))
  apply le_of_pow_le_pow_left₀ (by decide : 100000 ≠ (0:ℕ)) (by norm_num)
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    show 94844/100000 * (100000:ℕ) = ((94844:ℕ):ℝ) by norm_num, Real.rpow_natCast,
    show (1929796/1000000:ℝ) = 2*v by unfold v; norm_num]
  calc
    _ = (2:ℝ)^94844 * 1 := by rw [mul_one]
    _ ≤ (2:ℝ)^94844 * (((v^20*2)^125)^40 * 2^156) :=
      mul_le_mul_of_nonneg_left h₄ (by positivity)
    _ = _ := by
      rw [← pow_mul, mul_pow, ← pow_mul v, mul_pow, mul_comm (v^_),
        mul_right_comm _ (v^_), ← pow_add, ← mul_assoc, ← pow_add]

private theorem schedule :
    Slope.Schedule 6400 32 37 343 2100 27 (964898/1000000) (94845/100000) where
  length := by decide
  limit := by decide
  units := by decide
  step := by intros; omega
  cut := by intros; omega
  cap := by intros; omega
  half := by norm_num
  upper := by convert upper_base.le using 1; norm_num
  rate := priced

/-- Four binary rounds followed by three translated estimates. -/
theorem image_rate : Slope.AtTime 32 239 (1929796/1000000) := by
  have start := Slope.start 32 4 (by decide) (950707/1000000) (by norm_num)
  have h₁ := schedule.next (d := 1135) (a' := 949303/1000000) start (by norm_num)
    (by norm_num) (by decide) (by norm_num) (by norm_num [Slope.compression])
  have h₂ := schedule.next (d := 309) (a' := 948685/1000000) h₁ (by norm_num)
    (by norm_num) (by decide) (by norm_num) (by norm_num [Slope.compression])
  apply schedule.step_at (d := 0) h₂ (by norm_num) (by norm_num) (by decide) (by norm_num)
  exact (Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
    (by norm_num [Slope.compression])).trans_le lower_base

theorem images :
    ∃ K : ℝ, 0 < K ∧ ∀ k s t : ℕ, 239*k ≤ 32*t →
      ((jointImage t s k).card:ℝ) ≤ K*(1929796/1000000:ℝ)^k := image_rate

theorem image_exponent : (1929796/1000000:ℝ) < (2:ℝ)^(94845/100000:ℝ) := upper_base

theorem image_min : (2:ℝ)^(94844/100000:ℝ) ≤ (1929796/1000000:ℝ) := lower_base

end Collatz.Barrier.Strong.Sym
