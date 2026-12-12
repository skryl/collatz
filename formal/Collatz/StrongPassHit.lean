import Collatz.StrongPassSites
import Collatz.StrongPassPower
import Collatz.BarrierPlanHit

/-!
# First landings at arbitrary dates

A prescribed set A may contain every possible first landing,
including landings delayed beyond the fast deadline.
-/

namespace Collatz.Barrier.Strong

open Finset Collatz.Descent Collatz.Mean
open scoped Classical

theorem suitable : Plan.Suitable schedule := ⟨by norm_num [schedule], lift_compare⟩

theorem cost_pos (R : ℕ) (A : Finset ℕ) : 0 < cost R A :=
  Plan.cost_pos schedule R A

/-- Uniform over sets A, including destinations reached arbitrarily late. -/
theorem uniform_prior (h : Rate) (c : ℝ) (hc : 1 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℕ, ∀ X ≥ 2^R, ∀ A : Finset ℕ,
      (((Icc 1 X).filter (BadLanding R A)).card:ℝ) ≤ K * X * c^R * cost R A :=
  Plan.uniform_prior schedule suitable h c hc

end Collatz.Barrier.Strong
