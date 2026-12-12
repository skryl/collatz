import Collatz.StrongPassCompare
import Collatz.BarrierPlanFinite

/-!
# Finite descent with a short obstruction estimate

The constants are normalized to the previous passage bound at rank
`stage R`, times a polynomial in R. This keeps the digit transfer
independent of both the short schedule and its counting details.
-/

namespace Collatz.Barrier.Strong.Fast

open Finset
open scoped Classical

theorem certificate : Plan.Certificate schedule :=
  ⟨enough, stage_lower, stage_compare⟩

noncomputable def factor (R : ℕ) (J : ℝ) : ℝ :=
  4480000 * (stage R+33:ℝ) * (1+J) * (9659067/10000000:ℝ)^stage R

open Collatz.Passage

/-- Normalization to the original base estimate with an empty landing set. -/
theorem avg_base (h : Rate) :
    ∃ K : ℝ, 0 < K ∧ ∀ R ≥ 10000000, ∀ x N : ℕ, 2^R ≤ N → N ≤ 2^x →
      avg N (loss R ∅ (128*x)) ≤
        (1+K*(R+1:ℝ)^4) * base x (stage R) ∅ :=
  Plan.avg_base schedule certificate h

end Collatz.Barrier.Strong.Fast
