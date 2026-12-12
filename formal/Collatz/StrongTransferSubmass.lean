import Collatz.StrongTransferLabels
import Collatz.BarrierPlanSubmass

/-!
# Bounds uniform in any family of branches or components

Only labels occupied below the cutoff are used in Cauchy–Schwarz.
The tail and the number of those labels both use the short estimate.
-/

namespace Collatz.Barrier.Strong

open Finset Filter Collatz.Mean Collatz.Branch
open scoped Classical

theorem terminal_compressed (h : Rate) (r : ℝ) (hr : 9657251/10000000 < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ R ≥ 8, ∀ {a p : ℕ → ℝ} {u v : ℝ},
      (∀ j, HasDensity (Member j) (a j)) → HasDensity Reaches v →
      (∀ j, 0 ≤ p j) → (∀ j, p j ≤ a j) → HasSum p u →
      u ≤ K*r^R + Real.sqrt (K*(19314502/10000000:ℝ)^R * ∑' j, p j ^ 2) := by
  rw [show (19314502/10000000:ℝ) = 2*schedule.localBase by norm_num [schedule]]
  exact Plan.terminal_compressed schedule suitable h r hr

theorem submass_compressed (h : Rate) (r : ℝ) (hr : 9657251/10000000 < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ R ≥ 8, ∀ {a p : ℕ → ℝ} {u : ℝ},
      (∀ m, HasDensity (Component m) (a m)) → HasSum a 1 →
      (∀ m, 0 ≤ p m) → (∀ m, p m ≤ a m) → HasSum p u →
      u ≤ K*r^R + Real.sqrt (K*(19314502/10000000:ℝ)^R * ∑' m, p m ^ 2) := by
  rw [show (19314502/10000000:ℝ) = 2*schedule.localBase by norm_num [schedule]]
  exact Plan.submass_compressed schedule suitable h r hr

end Collatz.Barrier.Strong
