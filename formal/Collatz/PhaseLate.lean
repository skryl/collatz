import Collatz.PhaseVisits

/-!
# Observing a periodic state at one late time

After the first-visit threshold, the distribution on every fixed
cycle is uniform even if the observation time and the requested
phase vary with the sample size. The argument also treats a single
transient state, whose exact occupation has zero density.
-/

namespace Collatz.Phase

open Finset Filter Topology Clock Mean Function
open scoped Classical

theorem card_overlap (N : ℕ) {P B C E : ℕ → Prop}
    (hb : ∀ n, B n → P n) (he : ∀ n, E n → P n) (h : ∀ n, B n → E n → C n) :
    count E N + count B N ≤ count C N + count P N := by
  have ha : anchors E N ∪ anchors B N ⊆ anchors P N := by
    intro n hn
    simp only [mem_union, mem_anchors] at hn
    exact mem_anchors.mpr (by
      rcases hn with ⟨l,u,f⟩ | ⟨l,u,f⟩
      · exact ⟨l,u,he n f⟩
      · exact ⟨l,u,hb n f⟩)
  have ht : anchors E N ∩ anchors B N ⊆ anchors C N := by
    intro n hn
    simp only [mem_inter, mem_anchors] at hn
    exact mem_anchors.mpr ⟨hn.1.1, hn.1.2.1, h n hn.2.2.2 hn.1.2.2⟩
  unfold count
  rw [← card_union_add_card_inter, add_comm]
  exact Nat.add_le_add (card_le_card ht) (card_le_card ha)

theorem transfer {P : ℕ → Prop} {B C E : ℕ → ℕ → Prop} {h a : ℝ}
    (hp : HasDensity P h)
    (hb : Tendsto (fun N => (count (B N) N : ℝ)/N) atTop (𝓝 h))
    (he : Tendsto (fun N => (count (E N) N : ℝ)/N) atTop (𝓝 a))
    (hb' : ∀ N n, B N n → P n) (hc' : ∀ N n, C N n → P n)
    (he' : ∀ N n, E N n → P n)
    (hi : ∀ N n, B N n → (C N n ↔ E N n)) :
    Tendsto (fun N => (count (C N) N : ℝ)/N) atTop (𝓝 a) := by
  have hlo := (he.add hb).sub hp
  have hup := (he.add hp).sub hb
  rw [add_sub_cancel_right] at hlo hup
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hup
  · intro N
    rw [sub_le_iff_le_add, ← add_div, ← add_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    simpa only [Nat.cast_add] using (Nat.cast_le (α:=ℝ)).mpr (card_overlap N (hb' N) (he' N) (fun n h => (hi N n h).mpr))
  · intro N
    rw [le_sub_iff_add_le, ← add_div, ← add_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    simpa only [Nat.cast_add] using (Nat.cast_le (α:=ℝ)).mpr (card_overlap N (hb' N) (hc' N) (fun n h => (hi N n h).mp))

theorem phase_iff {f : ℕ → ℕ} {t n k i d : ℕ} (hd : 0 < d)
    (hp : IsPeriodicPt f d t)
    (hin : Set.InjOn (fun m => f^[m] t) (Set.Iio d))
    (hi : i ≤ k) (ht : f^[i] n = t) (j : ℕ) :
    f^[k] n = f^[j] t ↔ i ≡ k+d-j%d [MOD d] := by
  have hs : f^[k] n = f^[k-i] t := by
    rw [← ht, ← iterate_add_apply, Nat.sub_add_cancel hi]
  rw [hs, ← hp.iterate_mod_apply (k-i), ← hp.iterate_mod_apply j,
    hin.eq_iff (Nat.mod_lt _ hd) (Nat.mod_lt _ hd)]
  have hl : j%d ≤ k+d := by have := Nat.mod_lt j hd; omega
  rw [← Nat.ModEq.add_iff_right (Nat.ModEq.refl (n:=d) (j%d)), Nat.sub_add_cancel hl]
  have h : i + j%d ≡ k+d [MOD d] ↔ i + j ≡ i + (k-i) [MOD d] := by
    simp [Nat.ModEq, Nat.add_mod_mod, Nat.add_sub_of_le hi]
  rw [h, Nat.ModEq.add_iff_left (Nat.ModEq.refl i)]
  exact eq_comm

theorem back_to_target {f : ℕ → ℕ} {t n k j d : ℕ} (hd : 0 < d)
    (hp : IsPeriodicPt f d t) (hx : f^[k] n = f^[j] t) :
    ∃ i, f^[i] n = t := by
  refine ⟨d-j%d+k, ?_⟩
  rw [iterate_add_apply, hx, ← hp.iterate_mod_apply j, ← iterate_add_apply,
    Nat.sub_add_cancel (Nat.mod_lt _ hd).le]
  exact hp

/-- A cycle together with its marked point and its exact period. -/
structure Cycle (f : ℕ → ℕ) (t d : ℕ) : Prop where
  pos : 0 < d
  lap : IsPeriodicPt f d t
  distinct : Set.InjOn (fun i => f^[i] t) (Set.Iio d)

theorem Cycle.minimal {f : ℕ → ℕ} {t : ℕ} (ht : t ∈ periodicPts f) :
    Cycle f t (minimalPeriod f t) :=
  ⟨minimalPeriod_pos_of_mem_periodicPts ht, isPeriodicPt_minimalPeriod f t,
    iterate_injOn_Iio_minimalPeriod⟩

/-- The error from replacing the current state by the terminal phase is
at most the fraction of eventual visitors still outstanding. -/
theorem cycle_limit {f : ℕ → ℕ} {t d : ℕ} (hd : Cycle f t d)
    {P : ℕ → Prop} {c : ℕ → ℕ} {h : ℝ}
    (hp : HasDensity P h) (hu : Uniform P c h)
    (hit : ∀ n, (∃ i, f^[i] n = t) → P n)
    (exactHit : ∀ n, P n → f^[c n] n = t)
    {k : ℕ → ℕ} (hb : Tendsto
      (fun N => (count (fun n => P n ∧ c n ≤ k N) N : ℝ)/N) atTop (𝓝 h))
    (j : ℕ → ℕ) :
    Tendsto (fun N => (count (fun n => f^[k N] n = f^[j N] t) N : ℝ)/N)
      atTop (𝓝 (h/d)) := by
  refine transfer hp hb (hu hd.pos (fun N => k N + d - j N%d))
    (fun _ _ hx => hx.1) ?_ (fun _ _ hx => hx.1) ?_
  · intro N n hn
    exact hit n (back_to_target hd.pos hd.lap hn)
  · intro N n hn
    rw [and_iff_right hn.1]
    exact phase_iff hd.pos hd.lap hd.distinct hn.2 (exactHit _ hn.1) _

theorem shortcut_cycle {t d : ℕ} (ht : 0 < t) (hd : Cycle shortcut t d)
    {h : ℝ} (hp : HasDensity (ReachesShortcut t) h)
    {k : ℕ → ℕ} (hk : Tendsto (cutoff 1 0 k) atTop atTop) (j : ℕ → ℕ) :
    Tendsto (fun N => (count (fun n => shortcut^[k N] n = shortcut^[j N] t) N : ℝ)/N)
      atTop (𝓝 (h/d)) := by
  obtain ⟨_,_,hp',hl,_⟩ := shortcut_targets ht
  obtain rfl := tendsto_nhds_unique hp hp'
  refine cycle_limit hd hp (Joint.fst (shortcut_joint hp)) (fun _ h => h)
    (fun _ h => shortcutVisit_spec h) ?_ j
  simp only [shortcutVisit_le_iff]
  exact hl.late k hk

theorem ordinary_cycle {t d : ℕ} (ht : 0 < t) (hd : Cycle collatz t d)
    {h : ℝ} (hp : HasDensity (ReachesTarget t) h)
    {k : ℕ → ℕ} (hk : Tendsto (cutoff 1 1 k) atTop atTop) (j : ℕ → ℕ) :
    Tendsto (fun N => (count (fun n => collatz^[k N] n = collatz^[j N] t) N : ℝ)/N)
      atTop (𝓝 (h/d)) := by
  obtain ⟨_,_,hp',hl⟩ := ordinary_targets ht
  obtain rfl := tendsto_nhds_unique hp hp'
  refine cycle_limit hd hp (ordinary_uniform hp) (fun _ h => h)
    (fun _ h => visit_spec h) ?_ j
  simp only [visit_le_iff]
  exact hl.late k hk

/-- Even a moving atom of a uniform clock has vanishing mass. -/
theorem atom {P : ℕ → Prop} {c : ℕ → ℕ} {h : ℝ} (hu : Uniform P c h)
    (k : ℕ → ℕ) :
    Tendsto (fun N => (count (fun n => P n ∧ c n = k N) N : ℝ)/N)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨d,hd⟩ := exists_nat_gt (max 0 (h/ε))
  have hd' := lt_of_le_of_lt (le_max_left _ _) hd
  have hh : h / d < ε := by
    rw [div_lt_iff₀ hd', mul_comm, ← div_lt_iff₀ hε]
    exact lt_of_le_of_lt (le_max_right _ _) hd
  filter_upwards [(hu (Nat.cast_pos.mp hd') k).eventually_lt_const hh] with N hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)) hN
  exact Nat.cast_le.mpr (count_mono fun n _ _ h => ⟨h.1, by rw [h.2]⟩)

theorem unique_hit {f : ℕ → ℕ} {t : ℕ} (ht : t ∉ periodicPts f)
    {n i j : ℕ} (hi : f^[i] n = t) (hj : f^[j] n = t) (hle : i ≤ j) : i = j := by
  by_contra hne
  apply ht
  refine ⟨j-i, by omega, ?_⟩
  change f^[j-i] t = t
  rw [← hi, ← iterate_add_apply, Nat.sub_add_cancel hle, hi, hj]

/-- Off the periodic points one need not assume any lower bound on
the sequence of observation times. -/
theorem shortcut_transient {t : ℕ} (ht : t ∉ periodicPts shortcut) (k : ℕ → ℕ) :
    Tendsto (fun N => (count (fun n => shortcut^[k N] n = t) N : ℝ)/N)
      atTop (𝓝 0) := by
  obtain ⟨_,_,hp⟩ := density (ReachesShortcut t) (t+1)
    (fun n hn => (reachesShortcut_step t n (by omega)).symm)
  have ha := atom (Joint.fst (shortcut_joint hp)) k
  refine squeeze_zero (fun _ => by positivity) ?_ ha
  intro N
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply count_mono
  intro n _ _ hn
  obtain ⟨h,hle⟩ := (shortcutVisit_le_iff t n (k N)).mpr ⟨k N, le_rfl, hn⟩
  exact ⟨h, unique_hit ht (shortcutVisit_spec h) hn hle⟩

theorem ordinary_transient {t : ℕ} (ht : t ∉ periodicPts collatz) (k : ℕ → ℕ) :
    Tendsto (fun N => (count (fun n => collatz^[k N] n = t) N : ℝ)/N)
      atTop (𝓝 0) := by
  obtain ⟨_,_,hp⟩ := target_density t
  have ha := atom (ordinary_uniform hp) k
  refine squeeze_zero (fun _ => by positivity) ?_ ha
  intro N
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply count_mono
  intro n _ _ hn
  obtain ⟨h,hle⟩ := (visit_le_iff t n (k N)).mpr ⟨k N, le_rfl, hn⟩
  exact ⟨h, unique_hit ht (visit_spec h) hn hle⟩

end Collatz.Phase
