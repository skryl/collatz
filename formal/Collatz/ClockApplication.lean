import Collatz.ClockLaw
import Collatz.ClockVisits
import Collatz.Budget

/-!
# First-visit limits on three clocks
-/

namespace Collatz.Clock

open Finset Filter Topology Collatz.Passage
open scoped Classical


open Collatz.Mean

theorem amplitude_pos {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 < a+b) :
    0 < amplitude a b := by
  have hα : 0 < alpha := alpha_pos
  have hr : 0 < rate a b := div_pos (by linarith) drift_pos
  exact add_pos_of_nonneg_of_pos hb (mul_pos hr hα)

/-- The ordinary upper bound also accounts for the cost of the
intermediate state that an odd shortcut skips. -/
theorem rate_lt_eight : rate 1 1 < 8 := by
  unfold rate
  rw [show (1:ℝ)+1/2 = 3/2 by norm_num]
  exact ordinary_cost

theorem rate_lt_five : rate 1 0 < 5 := by
  unfold rate
  have ha : alpha < 8 / 5 := by
    unfold alpha
    rw [div_lt_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))]
    have h := Real.log_lt_log (by norm_num : (0:ℝ)<3^5) (by norm_num : (3:ℝ)^5<2^8)
    rw [Real.log_pow, Real.log_pow] at h
    norm_num at h
    linarith
  rw [div_lt_iff₀ drift_pos]
  unfold drift
  linarith

theorem rate_lt_three : rate 0 1 < 3 := by
  have h := rate_lt_five
  unfold rate at *
  rw [div_lt_iff₀ drift_pos] at *
  linarith

/-- Hitting the target at or before the requested shortcut step. -/
def ShortcutBy (t k n : ℕ) : Prop := ∃ j ≤ k, shortcut^[j] n = t

/-- Hitting the target within the allowed number of odd inputs. -/
def OddBy (t k n : ℕ) : Prop := ∃ j, shortcut^[j] n = t ∧ oddInputs j n ≤ k

/-- An integer deadline event and its underlying additive clock. -/
structure Tracks (R : ℕ) (a b : ℝ) (P : ℕ → Prop) (s : ℕ → ℝ)
    (E : ℕ → ℕ → Prop) : Prop extends Additive R a b P s where
  zero : ¬ P 0
  nontrivial : amplitude a b ≠ 0
  event : ∀ k n, E k n ↔ P n ∧ s n ≤ k

theorem Tracks.law {R : ℕ} {a b h : ℝ} {P : ℕ → Prop} {s : ℕ → ℝ}
    {E : ℕ → ℕ → Prop} (ht : Tracks R a b P s E)
    (hh : h ∈ Set.Icc (0:ℝ) 1) (hp : HasDensity P h) :
    Law a b h E :=
  ht.toAdditive.law ht.zero hh hp ht.nontrivial ht.event

private theorem not_at_zero {F : ℕ → ℕ} (h : F 0 = 0) {t : ℕ} (ht : 0 < t) :
    ¬ ∃ j, F^[j] 0 = t := by
  rintro ⟨j,hj⟩
  exact ht.ne ((Function.iterate_fixed h j).symm.trans hj)

variable {t : ℕ} {h : ℝ}

theorem ordinary_tracks (ht : 0 < t) :
    Tracks t 1 1 (ReachesTarget t) (fun n => visit t n) (fun k => Deadline.By k t) := by
  have hs : Additive t 1 1 (ReachesTarget t) (fun n => visit t n) := by
    have h₂ : t < 2^t := Nat.lt_two_pow_self
    refine ⟨fun n hn => reachesTarget_step t n (h₂.trans hn), ?_⟩
    intro n hn hn'
    rw [visit_step t n (h₂.trans hn) hn']
    push_cast
    simp
  refine ⟨hs,(not_at_zero (F := collatz) rfl ht),
    (amplitude_pos (by norm_num) (by norm_num) (by norm_num)).ne',?_⟩
  intro k n
  rw [← visit_le_iff, Nat.cast_le]

theorem ordinary_law (ht : 0 < t)
    (hh : h ∈ Set.Icc (0:ℝ) 1) (hp : HasDensity (ReachesTarget t) h) :
    Law 1 1 h (fun k => Deadline.By k t) :=
  (ordinary_tracks ht).law hh hp

theorem shortcut_tracks (ht : 0 < t) :
    Tracks t 1 0 (ReachesShortcut t) (fun n => shortcutVisit t n) (ShortcutBy t) := by
  have hs : Additive t 1 0 (ReachesShortcut t) (fun n => shortcutVisit t n) := by
    have h₂ : t < 2^t := Nat.lt_two_pow_self
    refine ⟨fun n hn => reachesShortcut_step t n (h₂.trans hn).ne', ?_⟩
    intro n hn hn'
    rw [shortcutVisit_step t n (h₂.trans hn) hn']
    simp
  refine ⟨hs,(not_at_zero (F := shortcut) rfl ht),
    (amplitude_pos (by norm_num) (by norm_num) (by norm_num)).ne',?_⟩
  intro k n
  rw [ShortcutBy, ← shortcutVisit_le_iff, Nat.cast_le]

theorem shortcut_law (ht : 0 < t)
    (hh : h ∈ Set.Icc (0:ℝ) 1) (hp : HasDensity (ReachesShortcut t) h) :
    Law 1 0 h (ShortcutBy t) :=
  (shortcut_tracks ht).law hh hp

theorem odd_tracks (ht : 0 < t) :
    Tracks t 0 1 (ReachesShortcut t) (fun n => oddVisit t n) (OddBy t) := by
  have hs : Additive t 0 1 (ReachesShortcut t) (fun n => oddVisit t n) := by
    have h₂ : t < 2^t := Nat.lt_two_pow_self
    refine ⟨fun n hn => reachesShortcut_step t n (h₂.trans hn).ne', ?_⟩
    intro n hn hn'
    rw [oddVisit_step t n (h₂.trans hn) hn']
    simp
  refine ⟨hs,(not_at_zero (F := shortcut) rfl ht),
    (amplitude_pos (by norm_num) (by norm_num) (by norm_num)).ne',?_⟩
  intro k n
  rw [OddBy, ← oddVisit_le_iff, Nat.cast_le]

theorem odd_law (ht : 0 < t)
    (hh : h ∈ Set.Icc (0:ℝ) 1) (hp : HasDensity (ReachesShortcut t) h) :
    Law 0 1 h (OddBy t) :=
  (odd_tracks ht).law hh hp

theorem ordinary_targets (ht : 0 < t) :
    ∃ h : ℝ, h ∈ Set.Icc (0:ℝ) 1 ∧ HasDensity (ReachesTarget t) h ∧
      Law 1 1 h (fun k => Deadline.By k t) := by
  obtain ⟨h,hh,hp⟩ := target_density t
  exact ⟨h,hh,hp,ordinary_law ht hh hp⟩

theorem shortcut_targets (ht : 0 < t) :
    ∃ h : ℝ, h ∈ Set.Icc (0:ℝ) 1 ∧ HasDensity (ReachesShortcut t) h ∧
      Law 1 0 h (ShortcutBy t) ∧ Law 0 1 h (OddBy t) := by
  obtain ⟨h,hh,hp⟩ := density (ReachesShortcut t) (t+1)
    (fun n hn => (reachesShortcut_step t n (by omega)).symm)
  exact ⟨h,hh,hp,shortcut_law ht hh hp,odd_law ht hh hp⟩

/-- At target one the three limiting laws have the same total mass. -/
theorem clocks :
    ∃ h : ℝ, 0 < h ∧ h ≤ 1 ∧ (h = 1 ↔ Conjecture) ∧ HasDensity Reaches h ∧
      Law 1 1 h (fun k => Deadline.By k 1) ∧ Law 1 0 h (ShortcutBy 1) ∧
      Law 0 1 h Budget := by
  obtain ⟨h,hp,hu,he,hd,_⟩ := subcritical_coverage
  have hh := Set.mem_Icc.mpr ⟨hp.le,hu⟩
  have hf : ReachesShortcut 1 = Reaches := funext fun n =>
    propext (reaches_iff_shortcut n).symm
  have hd' : HasDensity (ReachesShortcut 1) h := by rwa [hf]
  exact ⟨h,hp,hu,he,hd,ordinary_law (t := 1) (by decide) hh hd,
    shortcut_law (by decide) hh hd',odd_law (t := 1) (by decide) hh hd'⟩

/-- Explicit center and variance coefficients per sample bit. -/
theorem clock_constants :
    rate 1 1 = 3/(2*drift) ∧ variance 1 1 = (1+alpha)^2/(4*drift^3) ∧
    rate 1 0 = 1/drift ∧ variance 1 0 = alpha^2/(4*drift^3) ∧
    rate 0 1 = 1/(2*drift) ∧ variance 0 1 = 1/(4*drift^3) := by
  have hd := drift_pos
  have ha : drift = 1 - alpha/2 := rfl
  unfold variance amplitude rate
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals
    field_simp
    first | (rw [ha]; ring) | norm_num

end Collatz.Clock
