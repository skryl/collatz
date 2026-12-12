import Collatz.FactorTightImage
import Collatz.SlopeTrace

/-!
# The smaller trace budget at a fixed deadline
-/

namespace Collatz.Barrier.Strong.Factor.Tight

open Finset Filter Trace Topology

theorem strict_gain : 1 - parityEntropy + 1/447 < 52285/1000000 := by
  linarith only [entropy_cost]

theorem image_gap :
    (1928814/1000000:ℝ) < (2:ℝ)^(parityEntropy - 1/447) := by
  apply image_exponent.trans
  apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
  linarith only [entropy_cost]

/-- The finite trace tests use this many shortcut steps at octave k. -/
def traceLength (k : ℕ) := if k = 0 then 24 else (6333*(k+2)+502)/503

private theorem bound : Slope.TraceBound traceLength (1928814/1000000) where
  length := by intro k; unfold traceLength; split <;> omega
  half := (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)).trans_le image_min
  uniform := by
    obtain ⟨K,hK,hb⟩ := images
    refine ⟨K+4,by positivity,fun k s => ?_⟩
    by_cases hk : k = 0
    · subst k
      have hx : (jointImage (traceLength 0) s (0+2)).card ≤ 4 :=
        card_image_le.trans (by simp)
      apply (Nat.cast_le (α := ℝ) |>.mpr hx).trans
      push_cast
      nlinarith
    · apply (hb (k+2) s _ (by unfold traceLength; split <;> omega)).trans
      gcongr
      linarith

/-- Cost of retaining the terminal values and computing a single test depth.
This does not bound the cost of evaluating each comparison. -/
theorem trace_budget :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ,
      (octaveBudget traceLength k : ℝ) ≤ C*(1928814/1000000:ℝ)^k :=
  bound.budget

/-- Even normalizing by the previous entropy base divided by 2^(1/447)
gives convergence to zero, at the fixed linear schedule. -/
theorem trace_saving :
    Tendsto (fun k : ℕ => (octaveBudget traceLength k : ℝ) /
      (2:ℝ)^((parityEntropy - 1/447)*k)) atTop (𝓝 0) :=
  bound.saving image_gap

/-- The two finite-comparison conditions remain equivalent to convergence
at the fixed schedule, and both use the smaller exponential budget. -/
theorem traces :
    (∃ C : ℝ, 0 < C ∧ ∀ k : ℕ,
      ((retainedValues traceLength k).card:ℝ) ≤ C*(1928814/1000000:ℝ)^k ∧
      ∀ M : ℕ, M.log2 = k →
        (compressedDepth (traceLength k) M : ℝ) ≤ C*(1928814/1000000:ℝ)^k) ∧
    ((CompressedStability traceLength ∧ CompressedIntervals traceLength) ↔ Conjecture) :=
  bound.traces

private theorem fixed_images :
    ∃ K : ℝ, 0 < K ∧ ∀ k s : ℕ,
      ((jointImage (13*k) s k).card:ℝ) ≤ K*(1928814/1000000:ℝ)^k := by
  obtain ⟨K,hK,h⟩ := images
  exact ⟨K,hK,fun k s => h k s _ (by omega)⟩

/-- Visits by an orbit segment with no repeated term. -/
theorem visits :
    ∃ K : ℝ, 0 < K ∧ ∀ x L s k : ℕ,
      Set.InjOn (fun i : ℕ => shortcut^[i] x) {i : ℕ | i < L} →
      (((range L).filter fun i => shortcut^[i] x ∈ Ico s (s+2^k)).card : ℝ) ≤
        K*(1928814/1000000:ℝ)^k + ↑(13*k : ℕ) :=
  Slope.visits (T := fun k => 13*k) fixed_images

/-- Periodic points from all cycles can be counted together. -/
theorem periodic :
    ∃ K : ℝ, 0 < K ∧ ∀ (A : Finset ℕ) (s k : ℕ), A ⊆ Ico s (s+2^k) →
      (∀ x ∈ A, ∃ j : ℕ, 0 < j ∧ shortcut^[j] x = x) →
      (A.card : ℝ) ≤ K*(1928814/1000000:ℝ)^k :=
  Slope.periodic (T := fun k => 13*k) fixed_images

end Collatz.Barrier.Strong.Factor.Tight
