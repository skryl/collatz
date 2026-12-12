import Collatz.FactorImage
import Collatz.SlopeTrace

/-!
# The smaller trace budget at a fixed deadline
-/

namespace Collatz.Barrier.Strong.Factor

open Finset Filter Trace Topology

theorem strict_gain : 1 - parityEntropy + 1/509 < 52013/1000000 := by
  linarith only [entropy_cost]

theorem image_gap :
    (1929178/1000000:ℝ) < (2:ℝ)^(parityEntropy - 1/509) := by
  apply image_exponent.trans
  apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
  linarith only [entropy_cost]

/-- The finite trace tests use this many shortcut steps at octave k. -/
def traceLength (k : ℕ) := (3821*(k+2)+502)/503

private theorem bound : Slope.TraceBound traceLength (1929178/1000000) where
  length := by intro k; unfold traceLength; omega
  half := (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)).trans_le image_min
  uniform := by
    obtain ⟨K,hK,hb⟩ := images
    exact ⟨K,hK,fun k s => hb _ _ _ (by unfold traceLength; omega)⟩

/-- Cost of retaining the terminal values and computing a single test depth.
This does not bound the cost of evaluating each comparison. -/
theorem trace_budget :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ,
      (octaveBudget traceLength k : ℝ) ≤ C*(1929178/1000000:ℝ)^k :=
  bound.budget

/-- Even normalizing by the previous entropy base divided by 2^(1/509)
gives convergence to zero, at the fixed linear schedule. -/
theorem trace_saving :
    Tendsto (fun k : ℕ => (octaveBudget traceLength k : ℝ) /
      (2:ℝ)^((parityEntropy - 1/509)*k)) atTop (𝓝 0) :=
  bound.saving image_gap

/-- The two finite-comparison conditions remain equivalent to convergence
at the fixed schedule, and both use the smaller exponential budget. -/
theorem traces :
    (∃ C : ℝ, 0 < C ∧ ∀ k : ℕ,
      ((retainedValues traceLength k).card:ℝ) ≤ C*(1929178/1000000:ℝ)^k ∧
      ∀ M : ℕ, M.log2 = k →
        (compressedDepth (traceLength k) M : ℝ) ≤ C*(1929178/1000000:ℝ)^k) ∧
    ((CompressedStability traceLength ∧ CompressedIntervals traceLength) ↔ Conjecture) :=
  bound.traces

end Collatz.Barrier.Strong.Factor
