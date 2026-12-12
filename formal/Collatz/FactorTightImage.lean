import Collatz.FactorTight
import Collatz.SlopeImage

/-!
# A sharper joint-image base using a smaller compulsory slope allowance
-/

namespace Collatz.Barrier.Strong.Factor.Tight

open Finset Function Trace
open scoped Classical

set_option exponentiation.threshold 512
set_option maxHeartbeats 700000

private theorem band :
    (2:ℝ)^(947714/1000000:ℝ) ≤ (2:ℝ)*(964407/1000000) ∧
      (2:ℝ)*(964407/1000000) < (2:ℝ)^(947715/1000000:ℝ) := by
  convert Slope.image_band (964407/1000000) (728401366/1000000000) (728401367/1000000000)
    (137764554/1000000000) (137764564/1000000000)
    947714 947715 286 285 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    using 1

theorem image_exponent : (1928814/1000000:ℝ) < (2:ℝ)^(947715/1000000:ℝ) := by
  convert band.2 using 1
  norm_num

theorem image_min : (2:ℝ)^(947714/1000000:ℝ) ≤ (1928814/1000000:ℝ) := by
  convert band.1 using 1
  norm_num

private theorem schedule :
    Slope.Layout (fun m => m/18) 5030 503 603 11 2650 27 (964407/1000000) (947715/1000000) where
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

/-- Three binary rounds followed by eight translated estimates. -/
theorem image_rate : Slope.AtTime 503 6333 (1928814/1000000) := by
  have start := Slope.start 503 3 (by decide) (9521013/10000000) (by norm_num)
  have h₁ := schedule.next (d := 2571) (a' := 9496433/10000000) start (by norm_num)
    (by norm_num) (by decide) (by norm_num) (by norm_num [Slope.compression])
  have h₂ := schedule.next (d := 1128) (a' := 9485617/10000000) h₁ (by norm_num)
    (by norm_num) (by decide) (by norm_num) (by norm_num [Slope.compression])
  have h₃ := schedule.next (d := 492) (a' := 9480846/10000000) h₂ (by norm_num)
    (by norm_num) (by decide) (by norm_num) (by norm_num [Slope.compression])
  have h₄ := schedule.next (d := 212) (a' := 9478741/10000000) h₃ (by norm_num)
    (by norm_num) (by decide) (by norm_num) (by norm_num [Slope.compression])
  have h₅ := schedule.next (d := 88) (a' := 9477811/10000000) h₄ (by norm_num)
    (by norm_num) (by decide) (by norm_num) (by norm_num [Slope.compression])
  have h₆ := schedule.next (d := 33) (a' := 9477398/10000000) h₅ (by norm_num)
    (by norm_num) (by decide) (by norm_num) (by norm_num [Slope.compression])
  have h₇ := schedule.next (d := 9) (a' := 9477218/10000000) h₆ (by norm_num)
    (by norm_num) (by decide) (by norm_num) (by norm_num [Slope.compression])
  apply schedule.step_at (d := 0) h₇ (by norm_num) (by norm_num) (by decide) (by norm_num)
  exact (Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
    (by norm_num [Slope.compression])).trans_le image_min

theorem images :
    ∃ K : ℝ, 0 < K ∧ ∀ k s t : ℕ, 6333*k ≤ 503*t →
      ((jointImage t s k).card:ℝ) ≤ K*(1928814/1000000:ℝ)^k := image_rate

end Collatz.Barrier.Strong.Factor.Tight
