import Collatz.BarrierPlanLabels
import Collatz.StrongTransferMass

/-!
# Compression of terminal labels and component representatives

When a label can change, its index is bounded by the size of the
state reached. Passing from rank q to q−1 therefore creates only O(q)
such labels in addition to those of the short barrier exceptions.
-/

namespace Collatz.Barrier.Strong

open Finset Collatz.Branch
open scoped Classical


theorem labels_card (h : Rate) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, ∀ f : ℕ → ℕ, Persistent f →
      (((Icc 1 (2^q)).image f).card:ℝ) ≤ C * (19314502/10000000:ℝ)^q := by
  rw [show (19314502/10000000:ℝ) = 2*schedule.localBase by norm_num [schedule]]
  exact Plan.labels_card schedule suitable h

theorem tags_card (h : Rate) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ,
      ((tags (2^q)).card:ℝ) ≤ C * (19314502/10000000:ℝ)^q := by
  rw [show (19314502/10000000:ℝ) = 2*schedule.localBase by norm_num [schedule]]
  exact Plan.tags_card schedule suitable h

end Collatz.Barrier.Strong
