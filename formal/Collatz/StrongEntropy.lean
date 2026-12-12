import Collatz.BarrierEntropy

/-!
# An upper bound on binary entropy at the critical frequency
-/

namespace Collatz.Barrier.Strong

open Finset Function
open scoped Classical

/-- This time use the tangent bound on the reciprocals of the two close ratios. -/
theorem entropy_upper : Trace.parityEntropy < 94996/100000 := by
  let x : ℝ := 63092975/100000000
  have hl := Real.log_two_gt_d9
  have hu := Real.log_two_lt_d9
  have hr := Real.log_three_gt_d9
  have hs := Real.log_three_lt_d9
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h₃ : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hp : x < Real.log 2 / Real.log 3 := by
    rw [lt_div_iff₀ h₃]
    unfold x
    linarith only [hl,hs]
  have hq : Real.log 2 / Real.log 3 ≤ 1 :=
    (div_le_iff₀ h₃).mpr (by linarith only [hu,hr])
  have hx : x ∈ Set.Icc (2:ℝ)⁻¹ 1 := by unfold x; constructor <;> norm_num
  have hx₀ : 0 < x := by unfold x; norm_num
  have hy : 0 < 1-x := by unfold x; norm_num
  have hb := Real.binEntropy_strictAntiOn hx ⟨hx.1.trans hp.le,hq⟩ hp
  have hf := Real.log_le_sub_one_of_pos
    (show (0:ℝ) < 2^2/(x^28*3^13) by positivity)
  have hg := Real.log_le_sub_one_of_pos
    (show (0:ℝ) < 2^59/((1-x)^24*3^59) by positivity)
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity)
    (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at hf hg
  have he : Real.binEntropy x < (94996/100000) * Real.log 2 := by
    rw [Real.binEntropy, Real.log_inv, Real.log_inv]
    unfold x at hf hg ⊢
    norm_num only [Nat.cast_ofNat] at hf hg
    linarith only [hl,hs,hf,hg]
  exact (div_lt_iff₀ h₂).mpr (hb.trans he)

private theorem scale {n m : ℕ} {v : ℝ} (h : n+(5000+m) = 100000) :
    ((2:ℝ)^n) * ((v^20*2)^125)^40 * 2^m = (2*v)^100000 := by
  rw [← pow_mul, mul_pow, ← pow_mul, mul_pow]
  conv_rhs => lhs; rw [← h, pow_add, pow_add]
  norm_num only [show 125*40 = 5000 by decide, show 20*5000 = 100000 by decide]
  simp only [mul_comm, mul_left_comm]

theorem image_base_lower : (2:ℝ)^(94968/100000:ℝ) ≤ 19314502/10000000 := by
  let v : ℝ := 9657251/10000000
  have hv : 0 < v := by unfold v; norm_num
  have h₁ : 99563/100000 ≤ v^20 * 2 := by unfold v; norm_num
  have h₂ : (578/1000:ℝ) ≤ (99563/100000:ℝ)^125 := by norm_num
  have h₃ : 1 ≤ (578/1000:ℝ)^40 * 2^32 := by norm_num
  have h₄ : 1 ≤ ((v^20*2)^125)^40 * 2^32 :=
    h₃.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num)
      (h₂.trans (pow_le_pow_left₀ (by norm_num) h₁ _)) _) (by positivity))
  apply le_of_pow_le_pow_left₀ (by decide : 100000 ≠ 0) (by norm_num)
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    show 94968/100000 * (100000:ℕ) = ((94968:ℕ):ℝ) by norm_num, Real.rpow_natCast,
    show (19314502/10000000:ℝ) = 2*v by unfold v; norm_num]
  have h₅ : (2:ℝ)^94968 * 1 ≤ 2^94968 * (((v^20*2)^125)^40 * 2^32) :=
    mul_le_mul_of_nonneg_left h₄ (by positivity)
  rw [mul_one, ← mul_assoc, scale (n := 94968) (m := 32) (by decide)] at h₅
  exact h₅

theorem image_base_upper : (19314502/10000000:ℝ) ≤ (2:ℝ)^(94973/100000:ℝ) := by
  let v : ℝ := 9657251/10000000
  have hv : 0 < v := by unfold v; norm_num
  have h₁ : v^20 * 2 ≤ 99564/100000 := by unfold v; norm_num
  have h₂ : (99564/100000:ℝ)^125 ≤ 58/100 := by norm_num
  have h₃ : (58/100:ℝ)^40 * 2^27 ≤ 1 := by norm_num
  have h₄ : ((v^20*2)^125)^40 * 2^27 ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      ((pow_le_pow_left₀ (by positivity) h₁ 125).trans h₂) _) (by positivity)) h₃
  apply le_of_pow_le_pow_left₀ (by decide : 100000 ≠ 0) (by positivity)
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    show 94973/100000 * (100000:ℕ) = ((94973:ℕ):ℝ) by norm_num, Real.rpow_natCast,
    show (19314502/10000000:ℝ) = 2*v by unfold v; norm_num]
  have h₅ : (2:ℝ)^94973 * (((v^20*2)^125)^40 * 2^27) ≤ 2^94973 * 1 :=
    mul_le_mul_of_nonneg_left h₄ (by positivity)
  rw [mul_one, ← mul_assoc, scale (n := 94973) (m := 27) (by decide)] at h₅
  exact h₅

end Collatz.Barrier.Strong
