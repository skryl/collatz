import Collatz.PhaseParity
import Collatz.PhaseTight

/-!
# A uniform bound on every atom, at every observation time

The cycle 1,2 contributes at most half of its own visiting mass to
any atom. Any other positive cycle has period at least three, and
its visitors contribute to the failure mass. Moving large atoms
are excluded by the diffuse bound.
-/

namespace Collatz.Phase

open Finset Filter Topology Clock Mean Function

private theorem periodic_bound {y d : ℕ} {s : ℝ}
    (hy : Cycle shortcut y d) (hp : HasDensity (ReachesShortcut y) s)
    (k : ℕ → ℕ) {a : ℝ} (ha : s/d < a) :
    ∀ᶠ N in atTop, (count (fun n => shortcut^[k N] n = y) N : ℝ)/N < a := by
  let j := fun N => k N + d - 0%d
  have hb := Joint.fst (shortcut_joint hp) hy.pos j
  filter_upwards [hb.eventually_lt_const ha] with N hn
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right (Nat.cast_le.mpr
    (count_mono ?_)) (Nat.cast_nonneg _)) hn
  intro n _ _ hw
  obtain ⟨h,hk⟩ := (shortcutVisit_le_iff y n (k N)).mpr ⟨k N,le_rfl,hw⟩
  exact ⟨h,(phase_iff hy.pos hy.lap hy.distinct hk (shortcutVisit_spec h) 0).mp hw⟩

theorem other_period {y d : ℕ} (hy : 2 < y) (hd : Cycle shortcut y d) : 3 ≤ d := by
  by_contra! h
  have h₁ := hd.pos
  have h₂ : shortcut^[d] y = y := hd.lap
  interval_cases d
  · change shortcut y = y at h₂
    unfold shortcut at h₂
    split at h₂ <;> omega
  · change shortcut (shortcut y) = y at h₂
    unfold shortcut at h₂
    split_ifs at h₂ <;> omega

theorem other_disjoint {y d : ℕ} (hy : 2 < y) (hd : Cycle shortcut y d)
    (n : ℕ) (hn : ReachesShortcut y n) : Fails n := by
  intro h
  obtain ⟨j,hj⟩ := hn
  have hh := (reaches_shortcut_iterate j n).mpr h
  rw [hj] at hh
  obtain ⟨k,hk⟩ := (reaches_iff_shortcut y).mp hh
  have h₁ := Nat.le_mul_of_pos_left k hd.pos
  have he : shortcut^[(d*k-k)%2] 1 = y := by
    rw [shortcut_one.lap.iterate_mod_apply,← hk,← iterate_add_apply,Nat.sub_add_cancel h₁]
    exact hd.lap.mul_const k
  rcases Nat.mod_two_eq_zero_or_one (d*k-k) with ha | ha
  · rw [ha] at he
    exact (by omega : 1 ≠ y) he
  · rw [ha] at he
    exact hy.ne he

private theorem fixed_cap {h : ℝ} (hh : h ∈ Set.Icc (0:ℝ) 1)
    (hp : HasDensity Reaches h) (y : ℕ) (k : ℕ → ℕ) {a : ℝ}
    (ha : max (h/2) ((1-h)/3) < a) :
    ∀ᶠ N in atTop, (count (fun n => shortcut^[k N] n = y) N : ℝ)/N < a := by
  have h₁ := lt_of_le_of_lt (le_max_left _ _) ha
  have h₂ := lt_of_le_of_lt (le_max_right _ _) ha
  have h₃ : 0 < a := lt_of_le_of_lt (div_nonneg hh.1 (by norm_num)) h₁
  have hp' : HasDensity (ReachesShortcut 1) h := by
    rw [show ReachesShortcut 1 = Reaches by
      funext n; exact propext (reaches_iff_shortcut n).symm]
    exact hp
  rcases le_or_gt y 2 with hy | hy
  · interval_cases y
    · filter_upwards with N
      have hm : ∀ n : ℕ, 0 < n → shortcut^[k N] n ≠ 0 :=
        fun n hn => (Bias.iter_pos hn _).ne'
      have hz : anchors (fun n => shortcut^[k N] n = 0) N = ∅ := by
        ext n
        simp only [mem_anchors,notMem_empty,iff_false]
        exact fun h => hm n h.1 h.2.2
      simpa only [count,hz,card_empty,Nat.cast_zero,zero_div] using h₃
    · exact periodic_bound shortcut_one hp' k (by simpa using h₁)
    · filter_upwards [periodic_bound shortcut_one hp' (fun N => k N+1)
        (by simpa using h₁)] with N hn
      refine lt_of_le_of_lt (div_le_div_of_nonneg_right (Nat.cast_le.mpr
        (count_mono ?_)) (Nat.cast_nonneg _)) hn
      intro n _ _ hw
      rw [iterate_succ_apply',hw]
      rfl
  by_cases hp₀ : y ∈ periodicPts shortcut
  · have hd := Cycle.minimal hp₀
    obtain ⟨s,hs,hp'',_⟩ := shortcut_targets (t := y) (by omega)
    have h₄ : s ≤ 1-h := le_of_tendsto_of_tendsto hp'' hp.compl (Eventually.of_forall
      fun N => div_le_div_of_nonneg_right (Nat.cast_le.mpr
        (count_mono fun n _ _ => other_disjoint hy hd n)) (Nat.cast_nonneg N))
    apply periodic_bound hd hp'' k
    exact lt_of_le_of_lt (div_le_div₀ (sub_nonneg.mpr hh.2) h₄
      (by norm_num) (by exact_mod_cast other_period hy hd)) h₂
  exact (shortcut_transient hp₀ k).eventually_lt_const h₃

theorem all_times {Q : ℕ → ℕ → Prop}
    (h : ∀ k : ℕ → ℕ, ∀ᶠ N in atTop, Q N (k N)) :
    ∀ᶠ N in atTop, ∀ k, Q N k := by
  have hw (N : ℕ) : ∃ k, Q N k → ∀ i, Q N i := by
    by_cases hh : ∀ i, Q N i
    · exact ⟨0,fun _ => hh⟩
    push Not at hh
    obtain ⟨k,hk⟩ := hh
    exact ⟨k,fun h' => (hk h').elim⟩
  choose k hk using hw
  filter_upwards [h k] with N hN
  exact hk N hN

theorem uniform_cap {h : ℝ} (hh : h ∈ Set.Icc (0:ℝ) 1)
    (hp : HasDensity Reaches h) {a : ℝ} (ha : max (h/2) ((1-h)/3) < a) :
    ∀ᶠ N in atTop, ∀ k y : ℕ, (count (fun n => shortcut^[k] n = y) N : ℝ)/N ≤ a := by
  have h₀ : 0 < a := lt_of_le_of_lt (div_nonneg hh.1 (by norm_num))
    (lt_of_le_of_lt (le_max_left _ _) ha)
  obtain ⟨B,N₀,hN₀⟩ := tail_bound (f := shortcut) shortcut_diffuse a h₀
  have hb : ∀ᶠ N in atTop, ∀ y ∈ range B, ∀ k : ℕ,
      (count (fun n => shortcut^[k] n = y) N : ℝ)/N < a :=
    (eventually_all_finset _).mpr (fun y _ => all_times fun k => fixed_cap hh hp y k ha)
  filter_upwards [hb,eventually_ge_atTop N₀] with N hn hN k y
  exact if hy : B ≤ y then hN₀ N hN k y hy
    else (hn y (mem_range.mpr (lt_of_not_ge hy)) k).le

end Collatz.Phase
