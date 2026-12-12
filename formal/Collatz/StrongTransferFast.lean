import Collatz.StrongPassNormal
import Collatz.BarrierPlanTransfer

/-!
# The improved exponent with the original adaptive deadline
-/

namespace Collatz.Barrier.Strong

open Finset Collatz.Passage
open scoped Classical

theorem Fast.uniform_avoidance (h : Rate) (r : ℝ) (hr : 9657257/10000000 < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ R X : ℕ,
      (((Icc 1 X).filter (Descent.Avoids R (128*(X.log2+1)))).card:ℝ) ≤
        K * X * r^R :=
  Plan.uniform_avoidance schedule Fast.certificate h r hr

theorem Fast.barrier_power (h : Rate) (a : ℝ) (ha : 0 < a)
    (hr : (9657257/10000000:ℝ) * (2:ℝ)^a < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ B > 0, ∀ X : ℕ, (Deadline.stalled B X).card * (B:ℝ)^a ≤ K * X :=
  Plan.barrier_power schedule Fast.certificate h a ha hr

theorem barrier_adaptive (h : Rate) :
    ∃ K : ℝ, 0 < K ∧ ∀ B > 0, ∀ X : ℕ,
      (Deadline.stalled B X).card * (B:ℝ)^(251573/5000000:ℝ) ≤ K * X :=
  Fast.barrier_power h _ (by norm_num) Fast.gain

end Collatz.Barrier.Strong
