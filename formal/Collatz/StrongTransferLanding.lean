import Collatz.BarrierPlanLanding
import Collatz.StrongPassHit
import Collatz.StrongTransferFast

/-!
# A uniform first-landing estimate with both deadlines
-/

namespace Collatz.Barrier.Strong

open Finset Collatz.Descent Collatz.Mean
open scoped Classical

/-- The clock affects only the avoidance term. -/
theorem landing_of_avoidance (h : Rate) {v : ℝ} (hv : 9657251/10000000 ≤ v)
    (t : ℕ → ℕ) (avoid : ∀ r : ℝ, v < r → ∃ K : ℝ, 0 < K ∧ ∀ R X : ℕ,
      (((Icc 1 X).filter (Descent.Avoids R (t X))).card : ℝ) ≤ K * X * r^R)
    (c : ℝ) (hc : 1 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℕ, ∀ X ≥ 2^R, ∀ A : Finset ℕ,
      (((Icc 1 X).filter (Rejected R A (t X))).card : ℝ) ≤
        K * X * c^R * (v^R + A.card / (2:ℝ)^R) :=
  Plan.landing_of_avoidance schedule suitable h hv t avoid c hc

theorem Fast.uniform_landing (h : Rate) (c : ℝ) (hc : 1 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℕ, ∀ X ≥ 2^R, ∀ A : Finset ℕ,
      (((Icc 1 X).filter (Rejected R A (128*(X.log2+1)))).card : ℝ) ≤
        K * X * c^R * ((9657257/10000000:ℝ)^R + A.card / (2:ℝ)^R) :=
  landing_of_avoidance h (by norm_num) (fun X => 128*(X.log2+1)) (Fast.uniform_avoidance h) c hc

end Collatz.Barrier.Strong
