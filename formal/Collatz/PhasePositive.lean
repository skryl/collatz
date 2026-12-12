import Collatz.PhaseCap

/-!
# Positive visiting mass on every positive periodic orbit

The shortcut image of an odd point is an ordinary target congruent
to two modulo three. Its ordinary visitors cannot skip it under
the shortcut map, and the cycle returns to the prescribed point.
-/

namespace Collatz.Phase

open Function Clock Mean

private theorem reaches_two_mod_three (n : ℕ) (hn : 0 < n) :
    ∃ j : ℕ, shortcut^[j] n % 3 = 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.mod_two_eq_zero_or_one n with hp | hp
    · have hs : shortcut n = n/2 := by simp [shortcut,hp]
      obtain ⟨j,hj⟩ := ih (shortcut n) (by omega) (shortcut_pos hn)
      exact ⟨j+1,hj⟩
    · refine ⟨1,?_⟩
      change shortcut n % 3 = 2
      simp [shortcut,hp]
      omega

theorem positive_cycle {y : ℕ} (hy : 0 < y) (ha : y ∈ periodicPts shortcut)
    {h : ℝ} (hp : HasDensity (ReachesShortcut y) h) : 0 < h := by
  obtain ⟨j,hj⟩ := reaches_two_mod_three y hy
  have hu : ¬ 3 ∣ shortcut^[j] y := by omega
  have he : shortcut^[j] y % 6 ≠ 4 := by omega
  apply hp.pos
  apply density_mono (target_positive_density hu)
  intro n hn
  obtain ⟨k,hk⟩ := (reachesTarget_iff_shortcut _ _ he).mp hn
  exact back_to_target (minimalPeriod_pos_of_mem_periodicPts ha)
    (isPeriodicPt_minimalPeriod shortcut y) hk

end Collatz.Phase
