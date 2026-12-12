import Collatz.BarrierPlanNormal
import Collatz.StrongPassFinite

/-!
# Normalization at the early stopping rank
-/

namespace Collatz.Barrier.Strong.Fast

open Collatz.Passage Finset
open scoped Classical

theorem bound_avg (h : Rate) (r : ℝ) (hr : 9657257/10000000 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ R ≥ 10000000, ∀ x N : ℕ, 2^R ≤ N → N ≤ 2^x →
      avg N (loss R ∅ (128*x)) ≤ C * r^R :=
  Plan.bound_avg schedule certificate h r hr

end Collatz.Barrier.Strong.Fast
