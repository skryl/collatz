import Collatz.Density
import Collatz.Reduction

/-!
# Conditional criteria for universal convergence

There are three estimates in the critical-window criterion. The first two
have paper arguments in this repository. Their formal proofs are pending.
The fixed-coefficient coverage estimate is the open mathematical step.
-/

namespace Collatz

/-- A variable-width criterion. The arithmetic and merger hypotheses are
separate from the remaining upper bound on missed windows. -/
theorem conjecture_of_windows {D : ℕ → ℕ} (transfer : UniformPrefixTransfer)
    (merge : MergerAbundance D) (sparse : SparseWindows D) : Conjecture := by
  intro n hn
  by_contra hf
  obtain ⟨d, N, _, h⟩ := many_missed_windows transfer merge (failure_positive_density hn hf)
  obtain ⟨X, hx, hs⟩ := sparse d N
  exact (h X hx).not_gt hs

/-- The positive coefficient A must be the same at every sample. -/
theorem conjecture_of_critical_windows {A : ℝ} (hA : 0 < A)
    (transfer : UniformPrefixTransfer)
    (merge : ∀ a : ℝ, 0 < a → MergerAbundance (criticalWidth a))
    (sparse : SparseWindows (criticalWidth A)) :
    ∀ n : ℕ, 0 < n → ∃ k : ℕ, collatz^[k] n = 1 :=
  conjecture_of_windows transfer (merge A hA) sparse

/-- The hit budget may grow with the sample. Counting only certified hits
gives a sufficient upper bound on the missed fraction. -/
theorem conjecture_of_budgeted_gaps {D k : ℕ → ℕ}
    (transfer : UniformPrefixTransfer) (merge : MergerAbundance D)
    (hd : ∀ X, 1 ≤ D X)
    (gaps : ∀ d N : ℕ, ∃ X ≥ N, d * gapSum (D X) 0 (X + D X)
      (anchors (Budget (k X)) (X + D X - 1)).sort < X) : Conjecture :=
  conjecture_of_windows transfer merge (sparse_of_gap_bound hd gaps)

end Collatz
