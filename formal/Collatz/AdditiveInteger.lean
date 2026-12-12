import Collatz.ClockCoverage
import Collatz.ClockDeadline

/-!
# An integer formula for the central ordinary deadline
-/

namespace Collatz.Additive

open Clock

/-- The last ordinary time before its deterministic center, computed
by comparing integer powers. The input is the size of the sample. -/
def centerStep (X : ℕ) : ℕ :=
  Nat.findGreatest (fun k => 4^k ≤ 2^(3*bits X)*3^k) (8*bits X)

private theorem below (X k : ℕ) :
    (4:ℕ)^k ≤ 2^(3*bits X)*3^k ↔ (k:ℝ) ≤ rate 1 1 * bits X := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h₄ : Real.log 4 = 2*Real.log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
    norm_num
  rw [show ((4:ℕ)^k ≤ 2^(3*bits X)*3^k) ↔
    (4:ℝ)^k ≤ 2^(3*bits X)*3^k by norm_cast]
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_mul (by positivity)
    (by positivity),Real.log_pow,Real.log_pow,Real.log_pow,h₄]
  push_cast
  unfold rate
  rw [div_mul_eq_mul_div,le_div_iff₀ drift_pos]
  unfold drift alpha
  field_simp
  constructor <;> intro h <;> linarith

theorem centerStep_eq (X : ℕ) : centerStep X = rounded 1 1 0 X := by
  have hh : 0 ≤ rate 1 1 * bits X :=
    mul_nonneg positive_rates.1.le (Nat.cast_nonneg _)
  rw [centerStep,rounded,zero_mul,add_zero,Nat.findGreatest_eq_iff]
  refine ⟨?_,fun _ => (below _ _).2 (Nat.floor_le hh),?_⟩
  · have hs := (Nat.floor_le hh).trans
      (mul_le_mul_of_nonneg_right rate_lt_eight.le (Nat.cast_nonneg (bits X)))
    exact_mod_cast hs
  · intro n hn _
    rw [below]
    exact not_le.mpr ((Nat.floor_lt hh).mp hn)

example : centerStep 64 = 50 := by decide +kernel
example : centerStep 1024 = 79 := by decide +kernel

end Collatz.Additive
