import Collatz.BarrierPlanCover
import Collatz.StrongPassRoute

/-!
# Counting short barrier obstructions

The initial octave, rank of failure, elapsed time and reconstruction
error cost at most four polynomial factors in the requested rank.
-/

namespace Collatz.Barrier.Strong

theorem lowerBad_card (h : Rate) :
    ∃ K : ℝ, 0 < K ∧ ∀ R ≥ 10000000, ∀ Q ≤ liftRank R,
      ((lowerBad R Q).card : ℝ) ≤ K * (R+1:ℝ)^4 * (2:ℝ)^Q * (9657251/10000000:ℝ)^R :=
  Plan.lowerBad_card schedule h

end Collatz.Barrier.Strong
