import Collatz.TraceCycles
import Collatz.TracePeriodic

/-!
# Applying a specified finite test at each target

The least ratio is computed by a finite maximum recurrence. Its two
comparisons on candidate peaks are equivalent to convergence. Specified
families such as the two inverse sums give sufficient comparisons.
-/

namespace Collatz.Trace

/-- Fixed threshold at every eligible candidate above the base and
arbitrarily small thresholds on whole intervals. -/
def Bounds (B : ℕ) (r : ℕ → ℝ) : Prop :=
  (∀ M > B, Valid M → PeakCandidate M → r M < 3 / 64) ∧
  (∀ d : ℕ, 0 < d → ∃ R : ℕ, B < R ∧ d ≤ R ∧
    ∀ M : ℕ, R ≤ M → 2 * M ≤ 3 * R → Valid M → PeakCandidate M → r M < 1 / d)

theorem conjecture_of_family {B : ℕ} (hb : Base B) (P : ∀ M, Test M)
    (h : Bounds B (fun M => (P M).ratio M M)) : Conjecture := by
  apply conjecture_of_candidates hb
  · exact fun M hm hv hp => ⟨P M, h.1 M hm hv hp⟩
  · intro d hd
    obtain ⟨R, hR, hdR, ht⟩ := h.2 d hd
    exact ⟨R, hR, hdR, fun M hl hu hv hp => ⟨P M, ht M hl hu hv hp⟩⟩

theorem conjecture_of_periodic_bounds {B : ℕ} (hb : Base B)
    (h : Bounds B (fun M => fullW M M / (M * finiteFloor M fullW))) : Conjecture :=
  conjecture_of_family hb periodicTest h

theorem conjecture_of_capped_bounds {B : ℕ} (hb : Base B) (K : ℕ → ℕ)
    (hk : ∀ M, (3 * M + 1).log2 + 4 ≤ K M)
    (h : Bounds B (fun M => W (K M) M M / (M * cappedFloor M (K M)))) : Conjecture :=
  conjecture_of_family hb (fun M => cappedTest M (K M) (hk M)) h

theorem optimal_bounds_iff (B : ℕ) :
    Bounds B (fun M => optimalRatio M M M) ↔ CandidatePeakBound B ∧ CandidateIntervalBound B := by
  have aux {M : ℕ} {r : ℝ} (hv : Valid M) :
      optimalRatio M M M < r ↔ ∃ P : Test M, P.ratio M M < r := by
    rw [← optimalTest_ratio M le_rfl hv]
    exact ⟨fun h => ⟨optimalTest M, h⟩, fun ⟨P, h⟩ => (optimal_le P hv).trans_lt h⟩
  constructor
  · rintro ⟨peak, interval⟩
    refine ⟨fun M hm hv hp => (aux hv).mp (peak M hm hv hp), ?_⟩
    intro d hd
    obtain ⟨R, hR, hdR, ht⟩ := interval d hd
    exact ⟨R, hR, hdR, fun M hl hu hv hp => (aux hv).mp (ht M hl hu hv hp)⟩
  · rintro ⟨peak, interval⟩
    refine ⟨fun M hm hv hp => (aux hv).mpr (peak M hm hv hp), ?_⟩
    intro d hd
    obtain ⟨R, hR, hdR, ht⟩ := interval d hd
    exact ⟨R, hR, hdR, fun M hl hu hv hp => (aux hv).mpr (ht M hl hu hv hp)⟩

/-- The comparison for the least ratio uses no existential choice of tests. -/
theorem optimal_candidate_criterion_iff :
    (∃ B : ℕ, Base B ∧ Bounds B (fun M => optimalRatio M M M)) ↔ Conjecture := by
  simp_rw [optimal_bounds_iff]
  exact candidate_criterion_iff

/-- The same interval comparisons with a second depth in place of
the uniform ceiling and the verified base. -/
theorem optimal_stability_iff :
    (StableMaxima ∧
      ∀ d : ℕ, 0 < d → ∃ R : ℕ, d ≤ R ∧
        ∀ M : ℕ, R ≤ M → 2 * M ≤ 3 * R → Valid M → PeakCandidate M →
          optimalRatio M M M < 1 / d) ↔ Conjecture := by
  rw [← no_base_criterion_iff]
  apply and_congr_right
  intro _
  constructor
  · intro h d hd
    obtain ⟨R, hdR, ht⟩ := h d hd
    refine ⟨R, hd.trans_le hdR, hdR, fun M hl hu hv hp => ⟨optimalTest M, ?_⟩⟩
    rw [optimalTest_ratio M le_rfl hv]
    exact ht M hl hu hv hp
  · intro h d hd
    obtain ⟨R, _, hdR, ht⟩ := h d hd
    refine ⟨R, hdR, fun M hl hu hv hp => ?_⟩
    obtain ⟨P, hP⟩ := ht M hl hu hv hp
    rw [← optimalTest_ratio M le_rfl hv]
    exact (optimal_le P hv).trans_lt hP

end Collatz.Trace
