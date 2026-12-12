import Collatz.TraceEntropy
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Comparison with the binary entropy threshold
-/

namespace Collatz.Barrier

open Finset Function
open scoped Classical

/-- A numerical upper bound on the entropy saving from one full period.
The powers 28 and 24 give ratios very close to one, where the tangent
upper bound for the logarithm has a small error. -/
theorem entropy_cost : 1 - Trace.parityEntropy < 100089/2000000 := by
  let x : ℝ := 63092976/100000000
  have hl := Real.log_two_gt_d9
  have hu := Real.log_two_lt_d9
  have hr := Real.log_three_gt_d9
  have hs := Real.log_three_lt_d9
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h₃ : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hp : (2:ℝ)⁻¹ ≤ Real.log 2 / Real.log 3 :=
    (le_div_iff₀ h₃).mpr (by linarith only [hl,hs])
  have hq : Real.log 2 / Real.log 3 < x := by
    rw [div_lt_iff₀ h₃]
    unfold x
    linarith only [hu,hr]
  have hx : x ∈ Set.Icc (2:ℝ)⁻¹ 1 := by unfold x; constructor <;> norm_num
  have hx₀ : 0 < x := by unfold x; norm_num
  have hy : 0 < 1-x := by unfold x; norm_num
  have hb := Real.binEntropy_strictAntiOn ⟨hp,hq.le.trans hx.2⟩ hx hq
  have hf := Real.log_le_sub_one_of_pos
    (show (0:ℝ) < x^28*3^13/2^2 by positivity)
  have hg := Real.log_le_sub_one_of_pos
    (show (0:ℝ) < (1-x)^24*3^59/2^59 by positivity)
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity)
    (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at hf hg
  have he : (1 - 100089/2000000) * Real.log 2 < Real.binEntropy x := by
    rw [Real.binEntropy, Real.log_inv, Real.log_inv]
    unfold x at hf hg ⊢
    norm_num only [Nat.cast_ofNat] at hf hg
    linarith only [hu,hr,hf,hg]
  unfold Trace.parityEntropy
  exact sub_lt_comm.mp ((lt_div_iff₀ h₂).mpr (he.trans hb))

end Collatz.Barrier
