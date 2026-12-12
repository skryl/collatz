import Collatz.PhaseOrder
import Collatz.PhaseMin
import Collatz.PhaseShear

/-!
# Joint occupations at deterministic deadlines

On the common first-visit basin the two hitting events are asymptotically
nested. Their joint mass is the smaller of their marginal masses, while
the two cycle phases are independent. This conclusion applies at the
centers of both Gaussian transitions as well as in the tails.
-/

namespace Collatz.Phase

open Filter Topology Function Clock Mean

private theorem hit_by_next_lap {f : ℕ → ℕ} {t d k j x : ℕ} (hd : Cycle f t d)
    (h : f^[k] x = f^[j] t) : ∃ i ≤ k+d, f^[i] x = t := by
  refine ⟨d-j%d+k, by omega, ?_⟩
  rw [iterate_add_apply, h, ← hd.lap.iterate_mod_apply j, ← iterate_add_apply,
    Nat.sub_add_cancel (Nat.mod_lt _ hd.pos).le]
  exact hd.lap

/-- The common visiting mass in a pair of deadlines, split by arbitrary
residues of the two clocks. The target is not required to be periodic. -/
theorem timed_joint_visits {t d e : ℕ} (hn : t%6 ≠ 4) (hd : 0 < d) (he : 0 < e)
    {a b : ℝ} {k L : ℕ → ℕ}
    (hk : Tendsto (fraction (ShortcutBy t) k) atTop (𝓝 a))
    (hL : Tendsto (fraction (fun i => Deadline.By i t) L) atTop (𝓝 b))
    (i j : ℕ → ℕ) :
    Tendsto (fun N => (count (fun n =>
      (ReachesTarget t n ∧ shortcutVisit t n ≤ k N ∧ visit t n ≤ L N) ∧
        shortcutVisit t n ≡ i N [MOD d] ∧ visit t n ≡ j N [MOD e]) N : ℝ)/N)
      atTop (𝓝 (min a b / (d*e))) := by
  have h₁ : Tendsto (fun N =>
      (count (fun n => ReachesTarget t n ∧ shortcutVisit t n ≤ k N) N : ℝ)/N)
      atTop (𝓝 a) := by
    simp only [fun n => reachesTarget_iff_shortcut t n hn, shortcutVisit_le_iff]
    exact hk
  have h₂ : Tendsto (fun N =>
      (count (fun n => ReachesTarget t n ∧ visit t n ≤ L N) N : ℝ)/N)
      atTop (𝓝 b) := by
    simp only [visit_le_iff]
    exact hL
  obtain ⟨_,_,hp⟩ := target_density t
  have hu := min_frequency (Joint.fst (visits_joint hn hp)) (visits_order hn)
    (fun N n => shortcutVisit t n ≡ i N [MOD d] ∧ visit t n ≡ j N [MOD e])
    (timed_visits_shortcut hn k h₁ hd he i j) (timed_visits_ordinary hn L h₂ hd he i j)
  rw [min_div_div_right (by positivity : (0:ℝ) ≤ (d:ℝ)*e)] at hu
  exact hu

theorem timed_joint {t d e : ℕ} (hn : t%6 ≠ 4)
    (hd : Cycle shortcut t d) (he : Cycle collatz t e)
    {a b : ℝ} {k L : ℕ → ℕ}
    (hk : Tendsto (fraction (ShortcutBy t) k) atTop (𝓝 a))
    (hL : Tendsto (fraction (fun i => Deadline.By i t) L) atTop (𝓝 b))
    (i j : ℕ → ℕ) :
    Tendsto (fun N => (count (fun n => shortcut^[k N] n = shortcut^[i N] t ∧
        collatz^[L N] n = collatz^[j N] t) N : ℝ)/N) atTop (𝓝 (min a b / (d*e))) := by
  have hl := timed_joint_visits hn hd.pos he.pos hk hL
    (fun N => k N+d-i N%d) (fun N => L N+e-j N%e)
  obtain ⟨_,_,hp⟩ := target_density t
  have hh := hl.add ((band_zero (Joint.fst (visits_joint hn hp)) k d).add
    (band_zero (ordinary_uniform hp) L e))
  rw [add_zero, add_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl hh ?_ ?_
  · intro N
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Nat.cast_le.mpr
    apply count_mono
    rintro n _ _ ⟨⟨hp,hs,ho⟩,hc,hv⟩
    have hst := shortcutVisit_spec ((reachesTarget_iff_shortcut t n hn).mp hp)
    exact ⟨(phase_iff hd.pos hd.lap hd.distinct hs hst _).mpr hc,
      (phase_iff he.pos he.lap he.distinct ho (visit_spec hp) _).mpr hv⟩
  · intro N
    dsimp only
    rw [← add_div, ← add_div, ← Nat.cast_add, ← Nat.cast_add]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Nat.cast_le.mpr
    refine le_trans (count_mono ?_) ((count_or_le _ _ _).trans
      (Nat.add_le_add_left (count_or_le _ _ _) _))
    rintro n _ _ ⟨hs,ho⟩
    obtain ⟨hs',hb⟩ := (shortcutVisit_le_iff _ _ _).mpr (hit_by_next_lap hd hs)
    obtain ⟨hp',hc⟩ := (visit_le_iff _ _ _).mpr (hit_by_next_lap he ho)
    rcases le_or_gt (shortcutVisit t n) (k N) with hx | hx
    · rcases le_or_gt (visit t n) (L N) with hy | hy
      · exact Or.inl ⟨⟨hp',hx,hy⟩,
          (phase_iff hd.pos hd.lap hd.distinct hx (shortcutVisit_spec hs') _).mp hs,
          (phase_iff he.pos he.lap he.distinct hy (visit_spec hp') _).mp ho⟩
      · exact Or.inr (Or.inr ⟨hp',hy,hc⟩)
    · exact Or.inr (Or.inl ⟨hp',hx,hb⟩)

/-- Simultaneous phases in the two Gaussian transitions. The deadlines
need not have the same scaled displacement from their centers. -/
theorem joint_transition {t d e : ℕ} (ht : 0 < t) (hn : t%6 ≠ 4)
    (hd : Cycle shortcut t d) (he : Cycle collatz t e)
    {h : ℝ} (hp : HasDensity (ReachesTarget t) h) {k L : ℕ → ℕ} {s r : ℝ}
    (hk : Tendsto (cutoff 1 0 k) atTop (𝓝 s))
    (hL : Tendsto (cutoff 1 1 L) atTop (𝓝 r)) (i j : ℕ → ℕ) :
    Tendsto (fun N => (count (fun n => shortcut^[k N] n = shortcut^[i N] t ∧
        collatz^[L N] n = collatz^[j N] t) N : ℝ)/N)
      atTop (𝓝 (h * min (gaussian 1 0 s) (gaussian 1 1 r) / (d*e))) := by
  have hp' : HasDensity (ReachesShortcut t) h := by
    simpa only [fun n => reachesTarget_iff_shortcut t n hn] using
      (show HasDensity (fun n => ReachesTarget t n) h from hp)
  obtain ⟨_,_,hp₁,hs,_⟩ := shortcut_targets ht
  obtain rfl := tendsto_nhds_unique hp' hp₁
  obtain ⟨_,hh,hp₀,hl⟩ := ordinary_targets ht
  obtain rfl := tendsto_nhds_unique hp hp₀
  simpa only [mul_min_of_nonneg _ _ hh.1] using timed_joint hn hd he
    (hs.transition k hk) (hl.transition L hL) i j

theorem joint_transition_one {h : ℝ} (hp : HasDensity Reaches h)
    {k L : ℕ → ℕ} {s r : ℝ} (hk : Tendsto (cutoff 1 0 k) atTop (𝓝 s))
    (hL : Tendsto (cutoff 1 1 L) atTop (𝓝 r)) (i j : ℕ → ℕ) :
    Tendsto (fun N => (count (fun n => shortcut^[k N] n = shortcut^[i N] 1 ∧
        collatz^[L N] n = collatz^[j N] 1) N : ℝ)/N)
      atTop (𝓝 (h * min (gaussian 1 0 s) (gaussian 1 1 r) / 6)) := by
  convert joint_transition (by decide) (by decide) shortcut_one ordinary_one hp hk hL i j using 2
  norm_num

end Collatz.Phase
