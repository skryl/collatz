import Collatz.StrongImageRate

/-!
# A shorter schedule and comparison with the entropy exponent

Seven translated binary rounds suffice before applying the four slope
descents. This reduces the required time to at most 12 times the rank.
-/

namespace Collatz.Barrier.Strong

open Finset Trace

private theorem start_fast : ImageRate 98 ((2:ℝ)^(94999/100000:ℝ)) := by
  refine ⟨8^7, by positivity, fun k s t ht => ?_⟩
  apply (jointImage_rounds 7 s k t (by omega)).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  exact mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg k)

/-- The shorter deadline retains the same exponential base as the input
slope bound. The time budget is expressed in fourteenths of the rank. -/
theorem image_fast_rate (h : UniformRate) : ImageRate 158 (19314502/10000000) := by
  have step {b : ℕ} {a a' : ℝ} (hi : ImageRate b ((2:ℝ)^a))
      (ha : 0 ≤ a) (ha' : a ≤ 1)
      (hx : 94973/100000 ≤ a') (hd : a*(999915/1000000) < a') :
      ImageRate (b+15) ((2:ℝ)^a') :=
    image_descent h hi ha ha'
      (image_base_upper.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hx))
      (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hd)
  have h₁ := step (a' := 94991/100000) start_fast
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h₂ := step (a' := 94983/100000) h₁
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h₃ := step (a' := 94975/100000) h₂
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply image_descent h h₃ (by norm_num) (by norm_num) le_rfl
  exact (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)).trans_le image_base_lower

/-- A bound uniform over all translates and shortcut times from 12k onwards. -/
theorem image_fast (h : UniformRate) :
    ∃ K : ℝ, 0 < K ∧ ∀ k s t : ℕ, 12*k ≤ t →
      ((jointImage t s k).card:ℝ) ≤ K*(19314502/10000000:ℝ)^k := by
  obtain ⟨K,hK,hb⟩ := image_fast_rate h
  exact ⟨K,hK,fun k s t ht => hb k s t (by omega)⟩

/-- An upper exponent from logarithmic tangent bounds. -/
theorem image_exponent : (19314502/10000000:ℝ) < (2:ℝ)^(949685/1000000:ℝ) := by
  let x : ℝ := 19314502/10000000
  let z : ℝ := 99891/100000
  have hx : 0 < x := by unfold x; norm_num
  have hz : 0 < z := by unfold z; norm_num
  have ha := Real.log_le_sub_one_of_pos
    (show (0:ℝ) < x^20/(2^19*z^3) by positivity)
  have hb := Real.log_le_sub_one_of_pos hz
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity)
    (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at ha
  have hc : Real.log x < (949685/1000000)*Real.log 2 := by
    unfold x at ha ⊢
    unfold z at ha hb
    norm_num only [Nat.cast_ofNat] at ha
    linarith only [ha,hb,Real.log_two_lt_d9]
  apply (Real.log_lt_log_iff hx (by positivity)).mp
  rw [Real.log_rpow (by norm_num)]
  exact hc

/-- Relative to the critical binary entropy, the exponent saving is
strictly greater than 1/3700. -/
theorem image_gap :
    (19314502/10000000:ℝ) < (2:ℝ)^(parityEntropy - 1/3700) := by
  apply image_exponent.trans
  apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
  linarith only [entropy_cost]

end Collatz.Barrier.Strong
