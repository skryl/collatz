import Collatz.FactorRate
import Collatz.SlopeImage
import Collatz.PacedFactor

/-!
# The factorial slide applied to the joint image
-/

namespace Collatz.Barrier.Strong.Factor

open Finset Function Trace
open scoped Classical

private theorem band :
    (2:ℝ)^(947986/1000000:ℝ) ≤ (2:ℝ)*(964589/1000000) ∧
      (2:ℝ)*(964589/1000000) < (2:ℝ)^(947987/1000000:ℝ) := by
  convert Slope.image_band (964589/1000000) (756416434/1000000000) (756416435/1000000000)
    (909175457/1000000000) (909175518/1000000000)
    947986 947987 14 13 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    using 1

theorem image_exponent : (1929178/1000000:ℝ) < (2:ℝ)^(947987/1000000:ℝ) := by
  convert band.2 using 1
  norm_num

theorem image_min : (2:ℝ)^(947986/1000000:ℝ) ≤ (1929178/1000000:ℝ) := by
  convert band.1 using 1
  norm_num

private theorem schedule :
    Slope.Layout (fun m => 19*m/10) 5030 503 603 377 2650 27 (964589/1000000) (947987/1000000) where
  length := by decide
  limit := by decide
  units := by decide
  step := by intros; omega
  height := by intros; omega
  cut := by intros; omega
  cap := by intros; omega
  half := by norm_num
  upper := by convert image_exponent.le using 1; norm_num
  rate := priced

/-- Four binary rounds followed by three translated estimates. -/
theorem image_rate : Slope.AtTime 503 3821 (1929178/1000000) := by
  have start := Slope.start 503 4 (by decide) (9507066/10000000) (by norm_num)
  have h₁ := schedule.next (d := 1388) (a' := 9490287/10000000) start (by norm_num)
    (by norm_num) (by decide) (by norm_num) (by norm_num [Slope.compression])
  have h₂ := schedule.next (d := 403) (a' := 9482893/10000000) h₁ (by norm_num)
    (by norm_num) (by decide) (by norm_num) (by norm_num [Slope.compression])
  apply schedule.step_at (d := 0) h₂ (by norm_num) (by norm_num) (by decide) (by norm_num)
  exact (Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
    (by norm_num [Slope.compression])).trans_le image_min

theorem images :
    ∃ K : ℝ, 0 < K ∧ ∀ k s t : ℕ, 3821*k ≤ 503*t →
      ((jointImage t s k).card:ℝ) ≤ K*(1929178/1000000:ℝ)^k := image_rate

end Collatz.Barrier.Strong.Factor
