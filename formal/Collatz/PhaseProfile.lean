import Collatz.PhaseCap

/-!
# Profiles for a single observation time

A profile gives the limiting fraction of the mass on each fixed
cycle that has arrived by the observation time, and bounds the total
mass of the observed states in every bounded set by the same fraction.
-/

namespace Collatz.Phase

open Filter Topology Finset Clock Mean Function

structure Profile (k : ℕ → ℕ) (G : ℝ) : Prop where
  pos : 0 < G
  cycle : ∀ {t d : ℕ}, 0 < t → Cycle shortcut t d → ∀ {p : ℝ},
    HasDensity (ReachesShortcut t) p → ∀ j : ℕ,
    Tendsto (fun N => (count (fun n => shortcut^[k N] n = shortcut^[j] t) N : ℝ)/N)
      atTop (𝓝 (p * G / d))
  capture : ∀ B : ℕ, ∀ a : ℝ, G < a →
    ∀ᶠ N in atTop, (count (fun n => shortcut^[k N] n < B) N : ℝ)/N ≤ a

variable {k : ℕ → ℕ} {G h : ℝ}

theorem late_profile (hk : Tendsto (cutoff 1 0 k) atTop atTop) : Profile k 1 := by
  refine ⟨one_pos,?_,?_⟩
  · intro t d ht hd p hp j
    simpa only [mul_one] using shortcut_cycle ht hd hp hk (fun _ => j)
  · intro B a ha
    filter_upwards [eventually_ge_atTop (1:ℕ)] with N hn
    exact le_trans ((div_le_one (Nat.cast_pos.mpr hn)).mpr
      (Nat.cast_le.mpr (Collatz.count_le _ _))) ha.le

theorem Profile.one (hg : Profile k G) (hp : HasDensity Reaches h) (j : ℕ) :
    Tendsto (fun N => (count (fun n => shortcut^[k N] n = shortcut^[j] 1) N : ℝ)/N)
      atTop (𝓝 (h * G / 2)) := by
  have hp' : HasDensity (ReachesShortcut 1) h := by
    rw [show ReachesShortcut 1 = Reaches by
      funext n; exact propext (reaches_iff_shortcut n).symm]
    exact hp
  simpa only [Nat.cast_ofNat] using hg.cycle (by decide) shortcut_one hp' j

private theorem Profile.fixed (hg : Profile k G) (hh : h ∈ Set.Icc (0:ℝ) 1)
    (hp : HasDensity Reaches h) (y : ℕ) {a : ℝ}
    (ha : max (h/2) ((1-h)/3) * G < a) :
    ∀ᶠ N in atTop, (count (fun n => shortcut^[k N] n = y) N : ℝ)/N < a := by
  have h₁ : h * G / 2 < a := by
    rw [mul_div_right_comm]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left _ _) hg.pos.le) ha
  have h₂ : (1-h) * G / 3 < a := by
    rw [mul_div_right_comm]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_right _ _) hg.pos.le) ha
  have h₃ : 0 < a := lt_of_le_of_lt (div_nonneg (mul_nonneg hh.1 hg.pos.le)
    (by norm_num)) h₁
  rcases le_or_gt y 2 with hy | hy
  · interval_cases y
    · filter_upwards with N
      have hz : anchors (fun n => shortcut^[k N] n = 0) N = ∅ := by
        ext n
        simp only [mem_anchors,notMem_empty,iff_false]
        exact fun h => (Bias.iter_pos h.1 _).ne' h.2.2
      simpa only [count,hz,card_empty,Nat.cast_zero,zero_div] using h₃
    · exact (hg.one hp 0).eventually_lt_const h₁
    · exact (hg.one hp 1).eventually_lt_const h₁
  by_cases hp₀ : y ∈ periodicPts shortcut
  · have hd := Cycle.minimal hp₀
    obtain ⟨s,_,hp'',_⟩ := shortcut_targets (t := y) (by omega)
    have h₄ : s ≤ 1-h := le_of_tendsto_of_tendsto hp'' hp.compl (Eventually.of_forall
      fun N => div_le_div_of_nonneg_right (Nat.cast_le.mpr
        (count_mono fun n _ _ => other_disjoint hy hd n)) (Nat.cast_nonneg N))
    have hh' := (hg.cycle (by omega) hd hp'' 0)
    exact hh'.eventually_lt_const (lt_of_le_of_lt
      (div_le_div₀ (mul_nonneg (sub_nonneg.mpr hh.2) hg.pos.le)
        (mul_le_mul_of_nonneg_right h₄ hg.pos.le) (by norm_num)
        (by exact_mod_cast other_period hy hd)) h₂)
  exact (shortcut_transient hp₀ k).eventually_lt_const h₃

theorem Profile.cap (hg : Profile k G) (hh : h ∈ Set.Icc (0:ℝ) 1)
    (hp : HasDensity Reaches h) {a : ℝ}
    (ha : max (h/2) ((1-h)/3) * G < a) :
    ∀ᶠ N in atTop, ∀ y : ℕ, (count (fun n => shortcut^[k N] n = y) N : ℝ)/N ≤ a := by
  have h₀ : 0 < a := lt_of_le_of_lt (mul_nonneg (le_max_of_le_left
    (div_nonneg hh.1 (by norm_num))) hg.pos.le) ha
  obtain ⟨B,N₀,hN₀⟩ := tail_bound (f := shortcut) shortcut_diffuse a h₀
  have hb : ∀ᶠ N in atTop, ∀ y ∈ range B,
      (count (fun n => shortcut^[k N] n = y) N : ℝ)/N < a :=
    (eventually_all_finset _).mpr (fun y _ => hg.fixed hh hp y ha)
  filter_upwards [hb,eventually_ge_atTop N₀] with N hn hN y
  exact if hy : B ≤ y then hN₀ N hN (k N) y hy
    else (hn y (mem_range.mpr (lt_of_not_ge hy))).le

end Collatz.Phase
