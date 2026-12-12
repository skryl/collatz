import Collatz.Density
import Collatz.Reduction
import Collatz.PairTail
import Collatz.UniformTransfer
import Collatz.CriticalMerger

/-!
# Conditional criteria for universal convergence

The only remaining mathematical hypothesis at critical width is
coverage for one fixed positive coefficient. The exponent and sample
sequence may be chosen freely subject to that condition.
-/

namespace Collatz

theorem uniformPrefixTransfer : UniformPrefixTransfer :=
  uniformPrefixTransfer_of_smallOffsets Pair.smallOffsets

/-- A variable-width criterion using the uniform prefix theorem. -/
theorem conjecture_of_windows {D : ℕ → ℕ}
    (merge : MergerAbundance D) (sparse : SparseWindows D) : Conjecture := by
  intro n hn
  by_contra hf
  obtain ⟨d, N, _, h⟩ := many_missed_windows uniformPrefixTransfer merge (failure_positive_density hn hf)
  obtain ⟨X, hx, hs⟩ := sparse d N
  exact (h X hx).not_gt hs

/-- A single failure forces a positive lower proportion of entirely failing
windows, at every sufficiently large sample and every fixed coefficient.
The proportion and cutoff may depend on the coefficient and the failure. -/
theorem counterexample_forces_critical_misses {n : ℕ} (hn : 0 < n) (hf : Fails n)
    (A : ℝ) (hA : 0 < A) :
    ∃ d N : ℕ, 0 < d ∧ ∀ X ≥ N, X ≤ d * count (Misses (criticalWidth A X)) X :=
  many_missed_windows uniformPrefixTransfer (critical_merger_abundance A hA)
    (failure_positive_density hn hf)

/-- The positive coefficient A must be the same at every sample. -/
theorem conjecture_of_critical_windows {A : ℝ} (hA : 0 < A)
    (sparse : SparseWindows (criticalWidth A)) :
    ∀ n : ℕ, 0 < n → ∃ k : ℕ, collatz^[k] n = 1 :=
  conjecture_of_windows (critical_merger_abundance A hA) sparse

/-- The hit budget may grow with the sample. Counting only certified hits
gives a sufficient upper bound on the missed fraction. -/
theorem conjecture_of_budgeted_gaps {D k : ℕ → ℕ}
    (merge : MergerAbundance D)
    (hd : ∀ X, 1 ≤ D X)
    (gaps : ∀ d N : ℕ, ∃ X ≥ N, d * gapSum (D X) 0 (X + D X)
      (anchors (Budget (k X)) (X + D X - 1)).sort < X) : Conjecture :=
  conjecture_of_windows merge (sparse_of_gap_bound hd gaps)

theorem sparse_of_conjecture (h : Conjecture) {D : ℕ → ℕ} (hd : ∀ X, 1 ≤ D X) :
    SparseWindows D := by
  intro d N
  refine ⟨N+1, by omega, ?_⟩
  have hempty : anchors (Misses (D (N+1))) (N+1) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro n hn
    obtain ⟨hpos, _, hm⟩ := mem_anchors.mp hn
    exact hm 0 (hd _) (h n hpos)
  simp [count, hempty]

theorem critical_coverage_iff {A : ℝ} (hA : 0 < A) :
    SparseWindows (criticalWidth A) ↔ Conjecture :=
  ⟨conjecture_of_critical_windows hA, fun h => sparse_of_conjecture h (criticalWidth_pos hA.le)⟩

/-- Sufficient finite gap certificates at the critical width. -/
theorem conjecture_of_critical_gaps {A : ℝ} (hA : 0 < A) (k : ℕ → ℕ)
    (gaps : ∀ d N : ℕ, ∃ X ≥ N, d * gapSum (criticalWidth A X) 0 (X + criticalWidth A X)
      (anchors (Budget (k X)) (X + criticalWidth A X - 1)).sort < X) : Conjecture :=
  conjecture_of_budgeted_gaps (critical_merger_abundance A hA) (criticalWidth_pos hA.le) gaps

end Collatz
