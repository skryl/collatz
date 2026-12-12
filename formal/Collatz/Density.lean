import Collatz.Predecessors
import CollatzPosDens.Main.EndpointNotThreeDvd

/-!
# The density implication for Collatz

The dependency is the implementation of the endpoint theorem. We never
import the upstream challenge statements. The quantitative statement counts
odd positive starts strictly below X. Our sample includes X as well.
-/

namespace Collatz

theorem target_count_lower {t : ℕ} (ht : ¬ 3 ∣ t) (X : ℕ) :
    ⌊collatzDensityDep t * X⌋₊ ≤ count (ReachesTarget t) X := by
  refine le_trans
    (positive_density_collatz_and_collatzAccel_reaches_of_not_three_dvd ht X)
    (odd_predecessor_bound t X _ ?_)
  intro n hn
  obtain ⟨ho, ⟨k, _, hk⟩, _⟩ := hn
  exact ⟨ho, k, hk⟩

theorem target_positive_density {t : ℕ} (ht : ¬ 3 ∣ t) :
    PositiveLowerDensity (ReachesTarget t) := by
  have hpos : 0 < t := by omega
  exact density_of_floor (density_constant_pos hpos) (target_count_lower ht)

/-- The set of positive integers reaching 1 has positive lower density. -/
theorem convergence_positive_density : PositiveLowerDensity Reaches :=
  target_positive_density (t := 1) (by decide)

/-- Any one positive counterexample forces positive lower density of failures. -/
theorem failure_positive_density {n : ℕ} (hn : 0 < n) (hf : Fails n) :
    PositiveLowerDensity Fails := by
  obtain ⟨t, _, ht, hft, _⟩ := exists_failure_target hn hf
  exact density_mono (target_positive_density ht) (fun _ => fails_of_reaches_target hft)

/-- Vanishing failure density along just one unbounded sequence is enough. -/
theorem conjecture_of_sparse_failures
    (sparse : ∀ d N : ℕ, ∃ X ≥ N, d * count Fails X < X) : Conjecture := by
  intro n hn
  by_contra hf
  obtain ⟨d, N, _, h⟩ := failure_positive_density hn hf
  obtain ⟨X, hx, hs⟩ := sparse d N
  exact (h X hx).not_gt hs

end Collatz
