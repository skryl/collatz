import Collatz.BarrierStage
import Collatz.BarrierTransferLanding
import Collatz.BarrierTransferMass
import Collatz.BarrierEntropy

/-!
# Uniform ordinary descent beyond the parity entropy exponent
-/

namespace Collatz.Barrier

open Finset Function
open scoped Classical

/-- Uniform decay in the target, at the original adaptive deadline. -/
theorem ordinary :
    ∃ K : ℝ, 0 < K ∧ ∀ B > 0, ∀ X : ℕ,
      (Deadline.stalled B X).card * (B:ℝ)^(500699/10000000:ℝ) ≤ K * X :=
  barrier_adaptive stage

/-- The saving beats that obtained by optimizing the one-period tilt. -/
theorem strict_gain : 1 - Trace.parityEntropy < 500699/10000000 :=
  entropy_cost.trans (by norm_num)

/-- Companion bound in the shortcut clock with a variable geometric base. -/
theorem shortcut_bound (r : ℝ) (hr : 96588952/100000000 < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ R X : ℕ,
      (((Icc 1 X).filter (Descent.Avoids R (128*(X.log2+1)))).card:ℝ) ≤
        K * X * r^R :=
  Fast.uniform_avoidance stage r hr

/-- The first landing is uniform over the choice of forbidden set. -/
theorem landing (c : ℝ) (hc : 1 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℕ, ∀ X ≥ 2^R, ∀ A : Finset ℕ,
      (((Icc 1 X).filter (Descent.Rejected R A (128*(X.log2+1)))).card : ℝ) ≤
        K * X * c^R * ((96588952/100000000:ℝ)^R + A.card / (2:ℝ)^R) :=
  Fast.uniform_landing stage c hc

/-- A forward-invariant property can be measured at a smaller rank. -/
theorem invariant (c : ℝ) (hc : 1 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℕ, ∀ X ≥ 2^R, ∀ P : ℕ → Prop,
      (∀ n, P n → P (shortcut n)) → (count P X : ℝ) ≤
        K * X * c^R * ((9658895/10000000:ℝ)^R + count P (2^R) / (2:ℝ)^R) :=
  forward stage c hc

end Collatz.Barrier
