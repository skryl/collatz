import Collatz.PhaseDeadline

/-!
# Occupation on a cycle through the first-visit transition

At a deterministic observation time, the probability of seeing any
chosen member of a given cycle is the probability of entering by then,
divided by the period, up to a vanishing error. The chosen member
may vary with the sample size.
-/

namespace Collatz.Phase

open Finset Filter Topology Clock Mean Function
open scoped Classical

theorem band_zero {P : ℕ → Prop} {c : ℕ → ℕ} {h : ℝ} (hu : Uniform P c h)
    (k : ℕ → ℕ) (d : ℕ) :
    Tendsto (fun N => (count (fun n => P n ∧ k N < c n ∧ c n ≤ k N+d) N : ℝ)/N)
      atTop (𝓝 0) := by
  induction d with
  | zero =>
    have hf (N n : ℕ) : (P n ∧ k N < c n ∧ c n ≤ k N) ↔ False :=
      iff_false_intro (fun h => (not_lt.mpr h.2.2) h.2.1)
    simp [count, anchors, hf]
  | succ d ih =>
    have ht := ih.add (atom hu (fun N => k N + d.succ))
    rw [add_zero] at ht
    refine squeeze_zero (fun _ => by positivity) ?_ ht
    intro N
    rw [← add_div, ← Nat.cast_add]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Nat.cast_le.mpr
    refine le_trans (count_mono ?_) (count_or_le _ _ _)
    intro n _ _ hn
    exact if he : c n ≤ k N+d then Or.inl ⟨hn.1,hn.2.1,he⟩ else
      Or.inr ⟨hn.1, by omega⟩

/-- An arbitrary moving state on the cycle. A visitor may enter the
cycle shortly before hitting the marked point. That ambiguity costs
at most one period of the first-visit distribution. -/
theorem timed_cycle {f : ℕ → ℕ} {t d : ℕ} (hd : Cycle f t d)
    {P : ℕ → Prop} {c : ℕ → ℕ} {a : ℝ}
    (hu : Uniform P c a) (hdue : DeadlineUniform P c)
    (hit : ∀ n i, f^[i] n = t → P n ∧ c n ≤ i)
    (exactHit : ∀ n, P n → f^[c n] n = t)
    {h : ℝ} {k : ℕ → ℕ} (hb : Tendsto
      (fun N => (count (fun n => P n ∧ c n ≤ k N) N : ℝ)/N) atTop (𝓝 h))
    (j : ℕ → ℕ) :
    Tendsto (fun N => (count (fun n => f^[k N] n = f^[j N] t) N : ℝ)/N)
      atTop (𝓝 (h/d)) := by
  have hl := hdue hd.pos (fun N => k N+d-j N%d) k hb
  have hh := hl.add (band_zero hu k d)
  rw [add_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl hh ?_ ?_
  · intro N
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Nat.cast_le.mpr
    exact count_mono fun n _ _ h =>
      (phase_iff hd.pos hd.lap hd.distinct h.2.2 (exactHit n h.1) _).mpr h.2.1
  · intro N
    dsimp only
    rw [← add_div, ← Nat.cast_add]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Nat.cast_le.mpr
    refine le_trans (count_mono ?_) (count_or_le _ _ _)
    intro n _ _ h
    have ht : f^[d - j N%d + k N] n = t := by
      rw [iterate_add_apply, h, ← hd.lap.iterate_mod_apply (j N),
        ← iterate_add_apply, Nat.sub_add_cancel (Nat.mod_lt _ hd.pos).le]
      exact hd.lap
    obtain ⟨hp,hc⟩ := hit _ _ ht
    rcases le_or_gt (c n) (k N) with hf | hf
    · exact Or.inl ⟨hp, (phase_iff hd.pos hd.lap hd.distinct hf (exactHit n hp) _).mp h, hf⟩
    · exact Or.inr ⟨hp,hf,by omega⟩

theorem shortcut_timed {t d : ℕ} (hd : Cycle shortcut t d) {h : ℝ} {k : ℕ → ℕ}
    (hb : Tendsto (fraction (ShortcutBy t) k) atTop (𝓝 h)) (j : ℕ → ℕ) :
    Tendsto (fun N => (count (fun n => shortcut^[k N] n = shortcut^[j N] t) N : ℝ)/N)
      atTop (𝓝 (h/d)) := by
  obtain ⟨_,_,hp⟩ := density (ReachesShortcut t) (t+1)
    (fun n hn => (reachesShortcut_step t n (by omega)).symm)
  refine timed_cycle hd (Joint.fst (shortcut_joint hp)) (shortcut_deadline t)
    (fun n i h => (shortcutVisit_le_iff t n i).mpr ⟨i, le_rfl, h⟩)
    (fun _ h => shortcutVisit_spec h) ?_ j
  simp only [shortcutVisit_le_iff]
  exact hb

theorem ordinary_timed {t d : ℕ} (hd : Cycle collatz t d) {h : ℝ} {k : ℕ → ℕ}
    (hb : Tendsto (fraction (fun i => Deadline.By i t) k) atTop (𝓝 h)) (j : ℕ → ℕ) :
    Tendsto (fun N => (count (fun n => collatz^[k N] n = collatz^[j N] t) N : ℝ)/N)
      atTop (𝓝 (h/d)) := by
  obtain ⟨_,_,hp⟩ := target_density t
  refine timed_cycle hd (ordinary_uniform hp) (ordinary_deadline t)
    (fun n i h => (visit_le_iff t n i).mpr ⟨i, le_rfl, h⟩)
    (fun _ h => visit_spec h) ?_ j
  simp only [visit_le_iff]
  exact hb

theorem shortcut_transition {t d : ℕ} (ht : 0 < t) (hd : Cycle shortcut t d)
    {a : ℝ} (hp : HasDensity (ReachesShortcut t) a) {k : ℕ → ℕ} {s : ℝ}
    (hk : Tendsto (cutoff 1 0 k) atTop (𝓝 s)) (j : ℕ → ℕ) :
    Tendsto (fun N => (count (fun n => shortcut^[k N] n = shortcut^[j N] t) N : ℝ)/N)
      atTop (𝓝 (a * gaussian 1 0 s / d)) := by
  obtain ⟨_,_,hp',hl,_⟩ := shortcut_targets ht
  obtain rfl := tendsto_nhds_unique hp hp'
  exact shortcut_timed hd (hl.transition _ hk) j

theorem ordinary_transition {t d : ℕ} (ht : 0 < t) (hd : Cycle collatz t d)
    {a : ℝ} (hp : HasDensity (ReachesTarget t) a) {k : ℕ → ℕ} {s : ℝ}
    (hk : Tendsto (cutoff 1 1 k) atTop (𝓝 s)) (j : ℕ → ℕ) :
    Tendsto (fun N => (count (fun n => collatz^[k N] n = collatz^[j N] t) N : ℝ)/N)
      atTop (𝓝 (a * gaussian 1 1 s / d)) := by
  obtain ⟨_,_,hp',hl⟩ := ordinary_targets ht
  obtain rfl := tendsto_nhds_unique hp hp'
  exact ordinary_timed hd (hl.transition _ hk) j

end Collatz.Phase
