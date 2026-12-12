import Collatz.Deadline

/-!
# First visits on the ordinary, shortcut and odd clocks

Every clock counts from time zero. A value of zero on a trajectory with
no hit is a placeholder, so each deadline equivalence retains its hit
predicate. Shortcut clocks use shortcut hits. The ordinary and shortcut
hit predicates agree for targets outside the residue class 4 modulo 6.
-/

namespace Collatz.Clock

open scoped Classical

noncomputable def visit (t n : ℕ) : ℕ :=
  if h : ReachesTarget t n then Nat.find h else 0

def ReachesShortcut (t n : ℕ) : Prop := ∃ j, shortcut^[j] n = t

noncomputable def shortcutVisit (t n : ℕ) : ℕ :=
  if h : ReachesShortcut t n then Nat.find h else 0

/-- Number of odd departures strictly before the first shortcut hit. -/
noncomputable def oddVisit (t n : ℕ) : ℕ := oddInputs (shortcutVisit t n) n

private theorem hit_next {F : ℕ → ℕ} {t n : ℕ} (hne : n ≠ t)
    (h : ∃ j, F^[j] n = t) : ∃ j, F^[j] (F n) = t := by
  obtain ⟨_ | j, hj⟩ := h
  · exact False.elim (hne hj)
  · rw [Function.iterate_succ_apply] at hj
    exact ⟨j, hj⟩

private theorem first_step {F : ℕ → ℕ} {t n : ℕ} (hne : n ≠ t)
    (h : ∃ j, F^[j] n = t) (h' : ∃ j, F^[j] (F n) = t) :
    Nat.find h = Nat.find h' + 1 := by
  apply le_antisymm
  · apply Nat.find_min' h
    rw [Function.iterate_succ_apply]
    exact Nat.find_spec h'
  · have ha := Nat.find_spec h
    have hp : 0 < Nat.find h := by
      by_contra! hz
      rw [Nat.eq_zero_of_le_zero hz] at ha
      exact hne ha
    have hb : F^[Nat.find h - 1] (F n) = t := by
      rw [← Function.iterate_succ_apply, show (Nat.find h - 1).succ = Nat.find h by omega]
      exact ha
    have := Nat.find_min' h' hb
    omega

theorem visit_le_iff (t n k : ℕ) :
    ReachesTarget t n ∧ visit t n ≤ k ↔ Deadline.By k t n := by
  constructor
  · rintro ⟨h, hb⟩
    rw [visit, dite_eq_left h] at hb
    exact ⟨_, hb, Nat.find_spec h⟩
  · rintro ⟨j, hj, he⟩
    have h : ReachesTarget t n := ⟨j, he⟩
    rw [visit, dite_eq_left h]
    exact ⟨h, (Nat.find_min' h he).trans hj⟩

theorem visit_spec {t n : ℕ} (h : ReachesTarget t n) :
    collatz^[visit t n] n = t := by
  rw [visit, dite_eq_left h]
  exact Nat.find_spec h

@[simp] theorem visit_self (t : ℕ) : visit t t = 0 :=
  Nat.eq_zero_of_le_zero (((visit_le_iff t t 0).mpr ⟨0, le_rfl, rfl⟩).2)

theorem visit_collatz_step (t n : ℕ) (hne : n ≠ t) (h : ReachesTarget t n) :
    visit t n = visit t (collatz n) + 1 := by
  have h' : ReachesTarget t (collatz n) := hit_next hne h
  rw [visit, visit, dite_eq_left h, dite_eq_left h']
  exact first_step hne h h'

/-- One shortcut step costs one ordinary step, plus an extra halving after
an odd input. The intermediate ordinary value must not be the target. -/
theorem visit_step_of_not_skipped (t n : ℕ) (hne : n ≠ t)
    (hs : n % 2 ≠ 0 → 3*n+1 ≠ t) (h : ReachesTarget t n) :
    visit t n = visit t (shortcut n) + (1 + n%2) := by
  rw [visit_collatz_step t n hne h]
  by_cases he : n % 2 = 0
  · simp [collatz, shortcut, he]
  · have hc : collatz n ≠ t := by simpa [collatz, he] using hs he
    have h' : ReachesTarget t (collatz n) := hit_next hne h
    rw [visit_collatz_step _ _ hc h', shortcut_eq_two_steps he]
    omega

theorem visit_step (t n : ℕ) (hn : t < n) (h : ReachesTarget t n) :
    visit t n = visit t (shortcut n) + (1 + n%2) :=
  visit_step_of_not_skipped t n hn.ne' (by intros; omega) h

theorem shortcutVisit_le_iff (t n k : ℕ) :
    ReachesShortcut t n ∧ shortcutVisit t n ≤ k ↔ ∃ i ≤ k, shortcut^[i] n = t := by
  constructor
  · rintro ⟨h, hb⟩
    rw [shortcutVisit, dite_eq_left h] at hb
    exact ⟨_, hb, Nat.find_spec h⟩
  · rintro ⟨j, hj, he⟩
    have h : ReachesShortcut t n := ⟨j, he⟩
    rw [shortcutVisit, dite_eq_left h]
    exact ⟨h, (Nat.find_min' h he).trans hj⟩

theorem shortcutVisit_spec {t n : ℕ} (h : ReachesShortcut t n) :
    shortcut^[shortcutVisit t n] n = t := by
  rw [shortcutVisit, dite_eq_left h]
  exact Nat.find_spec h

@[simp] theorem shortcutVisit_self (t : ℕ) : shortcutVisit t t = 0 :=
  Nat.eq_zero_of_le_zero (((shortcutVisit_le_iff t t 0).mpr ⟨0, le_rfl, rfl⟩).2)

theorem shortcutVisit_step_of_ne (t n : ℕ) (hne : n ≠ t) (h : ReachesShortcut t n) :
    shortcutVisit t n = shortcutVisit t (shortcut n) + 1 := by
  have h' : ReachesShortcut t (shortcut n) := hit_next hne h
  rw [shortcutVisit, shortcutVisit, dite_eq_left h, dite_eq_left h']
  exact first_step hne h h'

theorem shortcutVisit_step (t n : ℕ) (hn : t < n) (h : ReachesShortcut t n) :
    shortcutVisit t n = shortcutVisit t (shortcut n) + 1 :=
  shortcutVisit_step_of_ne t n hn.ne' h

theorem oddVisit_le_iff (t n k : ℕ) :
    ReachesShortcut t n ∧ oddVisit t n ≤ k ↔
      ∃ i, shortcut^[i] n = t ∧ oddInputs i n ≤ k := by
  constructor
  · rintro ⟨h, hb⟩
    exact ⟨_, shortcutVisit_spec h, hb⟩
  · rintro ⟨i, hi, hb⟩
    obtain ⟨h, hle⟩ := (shortcutVisit_le_iff t n i).mpr ⟨i, le_rfl, hi⟩
    obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le hle
    rw [hl, oddInputs_add_steps] at hb
    exact ⟨h, by unfold oddVisit; omega⟩

@[simp] theorem oddVisit_self (t : ℕ) : oddVisit t t = 0 := by
  simp [oddVisit, oddInputs]

theorem oddVisit_step_of_ne (t n : ℕ) (hne : n ≠ t) (h : ReachesShortcut t n) :
    oddVisit t n = oddVisit t (shortcut n) + n%2 := by
  rw [oddVisit, shortcutVisit_step_of_ne t n hne h, oddInputs, oddVisit]

theorem oddVisit_step (t n : ℕ) (hn : t < n) (h : ReachesShortcut t n) :
    oddVisit t n = oddVisit t (shortcut n) + n%2 :=
  oddVisit_step_of_ne t n hn.ne' h

theorem reachesTarget_step_of_not_skipped (t n : ℕ) (hne : n ≠ t)
    (hs : n % 2 ≠ 0 → 3*n+1 ≠ t) :
    ReachesTarget t n ↔ ReachesTarget t (shortcut n) := by
  constructor
  · intro h
    have h' : ReachesTarget t (collatz n) := hit_next hne h
    by_cases he : n % 2 = 0
    · rw [show shortcut n = collatz n by simp [collatz, shortcut, he]]
      exact h'
    · rw [shortcut_eq_two_steps he]
      have hc : collatz n ≠ t := by simpa [collatz, he] using hs he
      exact hit_next hc h'
  · rintro ⟨l, hl⟩
    refine ⟨l + (1 + oddInputs 1 n), ?_⟩
    rw [Function.iterate_add_apply, Deadline.exact_time]
    exact hl

theorem reachesTarget_step (t n : ℕ) (hn : t < n) :
    ReachesTarget t n ↔ ReachesTarget t (shortcut n) :=
  reachesTarget_step_of_not_skipped t n hn.ne' (by intros; omega)

theorem reachesShortcut_step (t n : ℕ) (hne : n ≠ t) :
    ReachesShortcut t n ↔ ReachesShortcut t (shortcut n) := by
  constructor
  · exact hit_next hne
  · rintro ⟨j, hj⟩
    exact ⟨j+1, by rw [Function.iterate_succ_apply]; exact hj⟩

/-- The only ordinary values that a shortcut can omit are 4 modulo 6. -/
theorem reachesTarget_iff_shortcut (t n : ℕ) (ht : t%6 ≠ 4) :
    ReachesTarget t n ↔ ReachesShortcut t n := by
  constructor
  · intro h
    generalize he : visit t n = j
    induction j using Nat.strong_induction_on generalizing n with
    | h j ih =>
      by_cases heq : n = t
      · exact ⟨0, heq⟩
      have hs : n%2 ≠ 0 → 3*n+1 ≠ t := by omega
      have h' := (reachesTarget_step_of_not_skipped t n heq hs).mp h
      rw [visit_step_of_not_skipped t n heq hs h] at he
      apply (reachesShortcut_step t n heq).mpr
      exact ih (visit t (shortcut n)) (by omega) _ h' rfl
  · rintro ⟨j, hj⟩
    exact ⟨j + oddInputs j n, by rw [Deadline.exact_time, hj]⟩

/-- The ordinary first-hit clock is the sum of the shortcut and odd
clocks for targets that cannot be skipped. This includes target one. -/
theorem visit_eq_shortcut_add_odd (t n : ℕ) (ht : t%6 ≠ 4) :
    visit t n = shortcutVisit t n + oddVisit t n := by
  by_cases h : ReachesTarget t n
  · generalize he : shortcutVisit t n = j
    induction j using Nat.strong_induction_on generalizing n with
    | h j ih =>
      by_cases heq : n = t
      · subst n
        simp at he ⊢
        exact he
      have hs : n%2 ≠ 0 → 3*n+1 ≠ t := by omega
      have h' := (reachesTarget_step_of_not_skipped t n heq hs).mp h
      have hc := (reachesTarget_iff_shortcut t n ht).mp h
      rw [shortcutVisit_step_of_ne t n heq hc] at he
      have hr := ih (shortcutVisit t (shortcut n)) (by omega) _ h' rfl
      rw [visit_step_of_not_skipped t n heq hs h, oddVisit_step_of_ne t n heq hc, hr]
      omega
  · have h' := mt (reachesTarget_iff_shortcut t n ht).mpr h
    simp [visit, oddVisit, shortcutVisit, h, h', oddInputs]

private theorem avoid_tail {t n j : ℕ} (ha : ∀ i < j+1, t < shortcut^[i] n) :
    ∀ i < j, t < shortcut^[i] (shortcut n) := by
  intro i hi
  rw [← Function.iterate_succ_apply]
  exact ha _ (Nat.succ_lt_succ hi)

theorem reachesTarget_prefix (t n j : ℕ) (ha : ∀ i < j, t < shortcut^[i] n) :
    ReachesTarget t n ↔ ReachesTarget t (shortcut^[j] n) := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, reachesTarget_step t n (ha 0 (by omega))]
    exact ih _ (avoid_tail ha)

theorem reachesShortcut_prefix (t n j : ℕ) (ha : ∀ i < j, t < shortcut^[i] n) :
    ReachesShortcut t n ↔ ReachesShortcut t (shortcut^[j] n) := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, reachesShortcut_step t n (ha 0 (by omega)).ne']
    exact ih _ (avoid_tail ha)

/-- A prefix above the target prices exactly the first j shortcut steps
on all three clocks. The endpoint at time j can itself be the target. -/
theorem visit_prefix (t n j : ℕ) (ha : ∀ i < j, t < shortcut^[i] n)
    (h : ReachesTarget t n) :
    visit t n = visit t (shortcut^[j] n) + (j + oddInputs j n) := by
  induction j generalizing n with
  | zero => simp [oddInputs]
  | succ j ih =>
    have hn : t < n := ha 0 (by omega)
    have h' := (reachesTarget_step t n hn).mp h
    rw [Function.iterate_succ_apply, oddInputs, visit_step t n hn h, ih _ (avoid_tail ha) h']
    omega

theorem shortcutVisit_prefix (t n j : ℕ) (ha : ∀ i < j, t < shortcut^[i] n)
    (h : ReachesShortcut t n) :
    shortcutVisit t n = shortcutVisit t (shortcut^[j] n) + j := by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    have hn : t < n := ha 0 (by omega)
    have h' := (reachesShortcut_step t n hn.ne').mp h
    rw [Function.iterate_succ_apply, shortcutVisit_step t n hn h, ih _ (avoid_tail ha) h']
    omega

theorem oddVisit_prefix (t n j : ℕ) (ha : ∀ i < j, t < shortcut^[i] n)
    (h : ReachesShortcut t n) :
    oddVisit t n = oddVisit t (shortcut^[j] n) + oddInputs j n := by
  rw [oddVisit, shortcutVisit_prefix t n j ha h, Nat.add_comm _ j, oddInputs_add_steps,
    Nat.add_comm]
  rfl

theorem ordinary_cost :
    let α := Real.log 3 / Real.log 2
    (3/2)/(1-α/2) < 8 := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpow := Real.log_lt_log (by positivity : 0 < (3:ℝ)^8)
    (by norm_num : (3:ℝ)^8 < 2^13)
  rw [Real.log_pow, Real.log_pow] at hpow
  have h : Real.log 3 / Real.log 2 < 13/8 := by
    rw [div_lt_iff₀ h2]
    norm_num at hpow
    linarith
  dsimp
  rw [div_lt_iff₀ (by linarith : 0 < 1 - (Real.log 3 / Real.log 2)/2)]
  linarith

end Collatz.Clock
