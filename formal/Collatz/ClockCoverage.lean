import Collatz.ClockCritical
import Collatz.ClockGaps

/-!
# Sharp window transitions for three finite clocks
-/

namespace Collatz.Clock

open Finset Filter Topology Collatz.Passage
open scoped Classical


open Collatz.Mean Collatz.Deadline

theorem ordinary : Tracks 1 1 1 Reaches (fun n => visit 1 n) (fun k => By k 1) :=
  ordinary_tracks (by decide)

theorem shortcuts : Tracks 1 1 0 Reaches (fun n => shortcutVisit 1 n) (ShortcutBy 1) := by
  rw [show Reaches = ReachesShortcut 1 from funext fun n => propext (reaches_iff_shortcut n)]
  exact shortcut_tracks (by decide)

theorem odds : Tracks 1 0 1 Reaches (fun n => oddVisit 1 n) Budget := by
  rw [show Reaches = ReachesShortcut 1 from funext fun n => propext (reaches_iff_shortcut n)]
  exact odd_tracks (t := 1) (by decide)

theorem positive_rates : 0 < rate 1 1 ∧ 0 < rate 1 0 ∧ 0 < rate 0 1 := by
  have hd := drift_pos
  unfold rate
  exact ⟨by positivity, by positivity, by positivity⟩

/-- A window gets no limiting gain over the anchor at these widths,
including when the deadline is right at the center. -/
theorem three_centers :
    ∃ h : ℝ, 0 < h ∧ h ≤ 1 ∧ (h = 1 ↔ Conjecture) ∧ HasDensity Reaches h ∧
      ∀ D : ℕ → ℕ, (∀ X, 1 ≤ D X) →
      Tendsto (fun X => ((D X).log2 : ℝ) / Real.sqrt X.log2) atTop (𝓝 0) →
      Tendsto (fun X => (scan (rounded 1 1 0 X) (D X) X : ℝ)/X) atTop (𝓝 (1-h/2)) ∧
      Tendsto (fun X => missed (ShortcutBy 1) (rounded 1 0 0 X) (D X) X)
        atTop (𝓝 (1-h/2)) ∧
      Tendsto (fun X => (budgetMissCount (rounded 0 1 0 X) (D X) X : ℝ)/X)
        atTop (𝓝 (1-h/2)) := by
  obtain ⟨h,hp,hu,he,hd,_⟩ := clocks
  have hh : h ∈ Set.Icc (0:ℝ) 1 := ⟨hp.le,hu⟩
  refine ⟨h,hp,hu,he,hd,?_⟩
  intro D hD hs
  simp only [scan_eq, budgetMissCount_eq_count]
  obtain ⟨h₁,h₂,h₃⟩ := positive_rates
  exact ⟨ordinary.short_center h₁ hh hd hD hs,shortcuts.short_center h₂ hh hd hD hs,
    odds.short_center h₃ hh hd hD hs⟩

theorem ordinary_transition {A : ℝ} (ha : 0 < A) (k D : ℕ → ℕ)
    (hd : ∀ᶠ X in atTop, 1 ≤ D X ∧ D X ≤ criticalWidth A X) :
    Tendsto (fun X => (scan (k X) (D X) X : ℝ)/X) atTop (𝓝 0) ↔
      Conjecture ∧ Tendsto (cutoff 1 1 k) atTop atTop := by
  simp only [scan_eq]
  exact ordinary.critical_iff positive_rates.1 ha k hd

theorem shortcut_transition {A : ℝ} (ha : 0 < A) (k D : ℕ → ℕ)
    (hd : ∀ᶠ X in atTop, 1 ≤ D X ∧ D X ≤ criticalWidth A X) :
    Tendsto (fun X => missed (ShortcutBy 1) (k X) (D X) X) atTop (𝓝 0) ↔
      Conjecture ∧ Tendsto (cutoff 1 0 k) atTop atTop :=
  shortcuts.critical_iff positive_rates.2.1 ha k hd

theorem odd_transition {A : ℝ} (ha : 0 < A) (k D : ℕ → ℕ)
    (hd : ∀ᶠ X in atTop, 1 ≤ D X ∧ D X ≤ criticalWidth A X) :
    Tendsto (fun X => (budgetMissCount (k X) (D X) X : ℝ)/X) atTop (𝓝 0) ↔
      Conjecture ∧ Tendsto (cutoff 0 1 k) atTop atTop := by
  simp only [budgetMissCount_eq_count]
  exact odds.critical_iff positive_rates.2.2 ha k hd

theorem sparse_scan_iff {A : ℝ} (ha : 0 < A) (k D : ℕ → ℕ)
    (hd : ∀ᶠ X in atTop, 1 ≤ D X ∧ D X ≤ criticalWidth A X) :
    (∀ d N : ℕ, ∃ X ≥ N, d * scan (k X) (D X) X < X) ↔
      Conjecture ∧ ∀ T : ℝ, ∃ᶠ X in atTop, T < cutoff 1 1 k X := by
  rw [tiny_iff (fun X => scan (k X) (D X) X)]
  simp only [scan_eq]
  exact ordinary.sparse_iff positive_rates.1 ha k hd

theorem budget_sparse_iff {A : ℝ} (ha : 0 < A) (k D : ℕ → ℕ)
    (hd : ∀ᶠ X in atTop, 1 ≤ D X ∧ D X ≤ criticalWidth A X) :
    (∀ d N : ℕ, ∃ X ≥ N, d * budgetMissCount (k X) (D X) X < X) ↔
      Conjecture ∧ ∀ T : ℝ, ∃ᶠ X in atTop, T < cutoff 0 1 k X := by
  rw [tiny_iff (fun X => budgetMissCount (k X) (D X) X)]
  simp only [budgetMissCount_eq_count]
  exact odds.sparse_iff positive_rates.2.2 ha k hd

/-- Complete characterization of the odd-input budgets for the
original dyadic sorted gap sum to be little-o of the sample size. -/
theorem gap_transition (j : ℕ → ℕ) :
    Tendsto (fun L => (dyadicGaps (j L) L : ℝ) / (2:ℝ)^L) atTop (𝓝 0) ↔
      Conjecture ∧ Tendsto (fun L => ((j L:ℝ) - (L+1:ℝ)/(2-alpha)) /
        Real.sqrt (L+1:ℝ)) atTop atTop := by
  have hX : Tendsto (fun L : ℕ => (2:ℕ)^L) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun _ => Nat.lt_two_pow_self.le) tendsto_id
  have h := odds.sequence_iff positive_rates.2.2 (by norm_num : (0:ℝ)<1)
    (fun X => j X.log2) _ hX
    (D := width) (Eventually.of_forall fun _ => ⟨width_pos _,width_le _⟩)
  have he : rate 0 1 = 1/(2-alpha) := by
    rw [clock_constants.2.2.2.2.1, drift, show 2*(1-alpha/2) = 2-alpha by ring]
  have he' (L : ℕ) : 1/(2-alpha)*((L:ℝ)+1) = (L+1:ℝ)/(2-alpha) := by ring
  simpa only [missed, cutoff, bits, dyadicGaps_eq, budgetMissCount_eq_count,
    dyadic_width, dyadic_rank, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat,
    he, he'] using h

/-- A balanced merger alone does not give the same first visit.
The anchor can have visited the target before the merger. -/
theorem early_pair :
    BalancedMerger 3 2 4 ∧ By 2 1 4 ∧ ¬ By 2 1 5 ∧
      ShortcutBy 1 2 4 ∧ ¬ ShortcutBy 1 2 5 ∧ Budget 0 4 ∧ ¬ Budget 0 5 := by
  refine ⟨?_, ⟨2, le_rfl, rfl⟩, ?_, ⟨2, le_rfl, rfl⟩, ?_, by decide, by decide⟩
  · intro i hi
    interval_cases i <;> exact ⟨rfl,rfl⟩
  · rintro ⟨j,hj,he⟩
    interval_cases j <;> contradiction
  · rintro ⟨j,hj,he⟩
    interval_cases j <;> contradiction

end Collatz.Clock
