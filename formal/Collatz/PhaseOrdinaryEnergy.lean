import Collatz.PhaseOrdinaryMass

/-!
# Uniform ordinary-map collision probability

Follow each fixed residue class of the first visit clock. The events
increase with the deadline, so uniform approximation is available
even though occupation of the chosen state need not be monotone.
-/

namespace Collatz.Phase

open Finset Filter Topology Clock Mean Function

noncomputable def ordinaryAdmitted (N k : ℕ) : ℝ :=
  gaussian 1 1 (displacement 1 1 N k)

theorem ordinary_admitted_mem (N k : ℕ) : ordinaryAdmitted N k ∈ Set.Icc (0:ℝ) 1 :=
  (gaussian_curve (amplitude_pos (by norm_num) (by norm_num) (by norm_num)).ne').mem _

noncomputable def ordinaryEnergy (k N : ℕ) : ℝ :=
  matchRate (collatz^[k]) (collatz^[k]) N

private theorem ordinary_residue {y d : ℕ} (hy : 0 < y) (hd : Cycle collatz y d)
    (hd' : d = minimalPeriod collatz y) (j : ℕ → ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ k,
      |(count (fun n => ReachesTarget y n ∧ visit y n ≡ j N [MOD d] ∧ visit y n ≤ k) N : ℝ)/N -
        ordinaryMass y * ordinaryAdmitted N k| < ε := by
  have hp := (target_density y).choose_spec
  have hr : 0 < rate 1 1 := div_pos (by norm_num) drift_pos
  have hf : Curve (fun x => ordinaryMass y * gaussian 1 1 x) (ordinaryMass y) := by
    simpa only [mul_one] using (gaussian_curve
      (amplitude_pos (a:=1) (b:=1) (by norm_num) (by norm_num) (by norm_num)).ne').scale
        (ordinary_mass_nonneg y)
  let A := fun N k => (count
    (fun n => ReachesTarget y n ∧ visit y n ≡ j N [MOD d] ∧ visit y n ≤ k) N : ℝ)/N
  let M := fun N => (count (fun n => ReachesTarget y n ∧ visit y n ≡ j N [MOD d]) N : ℝ)/N
  refine hf.uniform (A := A) (M := M) ?_ (fun _ _ => by unfold A; positivity) ?_ ?_ ?_ he
  · intro N k l h
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
      (count_mono fun _ _ _ hn => ⟨hn.1,hn.2.1,hn.2.2.trans h⟩)) (Nat.cast_nonneg N)
  · intro N k
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
      (count_mono fun _ _ _ hn => ⟨hn.1,hn.2.1⟩)) (Nat.cast_nonneg N)
  · rw [ordinaryMass,ite_eq_left hy,← hd']
    exact ordinary_uniform hp.2 hd.pos j
  · intro x
    rw [ordinaryMass,ite_eq_left hy,← hd',div_mul_eq_mul_div]
    apply ordinary_deadline y hd.pos j (rounded 1 1 x)
    simp only [visit_le_iff]
    exact (ordinary_law hy hp.1 hp.2).transition _ (rounded_cutoff hr x)

theorem ordinary_state_uniform (y : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ k,
      |frequency (collatz^[k]) N y - ordinaryMass y * ordinaryAdmitted N k| < ε := by
  apply all_times
  intro k
  by_cases hy : 0 < y
  · by_cases hp : y ∈ periodicPts collatz
    · let d := minimalPeriod collatz y
      have hd := Cycle.minimal hp
      filter_upwards [ordinary_residue hy hd rfl (fun N => k N + d - 0%d) he] with N hn
      have eq (n : ℕ) : collatz^[k N] n = y ↔ ReachesTarget y n ∧
          visit y n ≡ k N + d - 0%d [MOD d] ∧ visit y n ≤ k N := by
        constructor
        · intro h
          obtain ⟨hr,hb⟩ := (visit_le_iff y n (k N)).mpr ⟨_,le_rfl,h⟩
          exact ⟨hr,(phase_iff hd.pos hd.lap hd.distinct hb (visit_spec hr) 0).mp h,hb⟩
        · rintro ⟨hr,hm,hb⟩
          exact (phase_iff hd.pos hd.lap hd.distinct hb (visit_spec hr) 0).mpr hm
      simpa only [frequency,eq] using hn (k N)
    have h := Metric.tendsto_nhds.mp (ordinary_transient hp k) ε he
    simpa only [ordinary_mass_eq_zero hp,zero_mul,Real.dist_eq,frequency] using h
  simp [Nat.eq_zero_of_not_pos hy,ordinary_frequency_zero,ordinaryMass,he]

theorem ordinary_states_uniform {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ k y,
      |frequency (collatz^[k]) N y - ordinaryMass y * ordinaryAdmitted N k| < ε := by
  obtain ⟨B,N₀,hB⟩ := tail_bound (f := collatz) ordinary_diffuse (ε/2) (by positivity)
  have hf : ∀ᶠ N : ℕ in atTop, ∀ y ∈ range B, ∀ k,
      |frequency (collatz^[k]) N y - ordinaryMass y * ordinaryAdmitted N k| < ε :=
    (eventually_all_finset _).mpr fun y _ => ordinary_state_uniform y he
  filter_upwards [hf,eventually_ge_atTop N₀] with N hn hN
  intro k y
  rcases lt_or_ge y B with hy|hy
  · exact hn y (mem_range.mpr hy) k
  have hu : ordinaryMass y ≤ ε/2 := by
    exact le_of_tendsto (ordinary_default_state y) ((eventually_ge_atTop N₀).mono
      fun M hm => hB M hm _ y hy)
  have h₁ : frequency (collatz^[k]) N y ≤ ε/2 := hB N hN k y hy
  have h₂ : ordinaryMass y * ordinaryAdmitted N k ≤ ε/2 :=
    (mul_le_of_le_one_right (ordinary_mass_nonneg y) (ordinary_admitted_mem N k).2).trans hu
  have h₃ : 0 ≤ frequency (collatz^[k]) N y := by unfold frequency; positivity
  have h₄ := mul_nonneg (ordinary_mass_nonneg y) (ordinary_admitted_mem N k).1
  rw [abs_lt]
  constructor <;> linarith only [h₁,h₂,h₃,h₄,he]

theorem ordinary_match_uniform {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ k l,
      |matchRate (collatz^[k]) (collatz^[l]) N -
        ordinaryCoefficient * ordinaryAdmitted N k * ordinaryAdmitted N l| < ε := by
  have hs : Tendsto (fun r => ∑ y ∈ range r, ordinaryMass y * ordinaryMass y)
      atTop (𝓝 ordinaryCoefficient) := by
    simpa only [ordinaryCoefficient,pow_two] using
      ordinary_mass_square_summable.hasSum.tendsto_sum_nat
  filter_upwards [ordinary_states_uniform (show 0 < ε/3 by positivity)] with N hN k l
  refine lt_of_le_of_lt (match_approx (show 0 ≤ ε/3 by positivity)
    (fun y => (hN k y).le) (fun y => (hN l y).le) (ordinary_admitted_mem N l)
    ordinary_mass_nonneg ordinary_mass_sum hs) ?_
  linarith

theorem ordinary_uniform_energy {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ k,
      |ordinaryEnergy k N - ordinaryCoefficient * ordinaryAdmitted N k ^ 2| < ε := by
  filter_upwards [ordinary_match_uniform he] with N hN k
  rw [pow_two,← mul_assoc]
  exact hN k k

theorem ordinary_energy_limit {k : ℕ → ℕ} {G : ℝ}
    (hg : Tendsto (fun N => ordinaryAdmitted N (k N)) atTop (𝓝 G)) :
    Tendsto (fun N => ordinaryEnergy (k N) N) atTop (𝓝 (ordinaryCoefficient * G^2)) := by
  have he : Tendsto (fun N => ordinaryEnergy (k N) N -
      ordinaryCoefficient * ordinaryAdmitted N (k N) ^ 2) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [ordinary_uniform_energy hε] with N hN
    rw [Real.dist_eq,sub_zero]
    exact hN (k N)
  simpa only [zero_add,sub_add_cancel] using he.add ((hg.pow 2).const_mul ordinaryCoefficient)

theorem ordinary_late_energy_limit {k : ℕ → ℕ} (hk : Tendsto (cutoff 1 1 k) atTop atTop) :
    Tendsto (fun N => ordinaryEnergy (k N) N) atTop (𝓝 ordinaryCoefficient) := by
  have hc : Curve (gaussian 1 1) 1 :=
    gaussian_curve (amplitude_pos (by norm_num) (by norm_num) (by norm_num)).ne'
  simpa only [one_pow,mul_one] using ordinary_energy_limit (k:=k) (G:=1) (hc.top.comp hk)

theorem ordinary_transition_energy_limit {k : ℕ → ℕ} {s : ℝ}
    (hk : Tendsto (cutoff 1 1 k) atTop (𝓝 s)) :
    Tendsto (fun N => ordinaryEnergy (k N) N) atTop
      (𝓝 (ordinaryCoefficient * (gaussian 1 1 s)^2)) := by
  have hc : Curve (gaussian 1 1) 1 :=
    gaussian_curve (amplitude_pos (by norm_num) (by norm_num) (by norm_num)).ne'
  exact ordinary_energy_limit (hc.cont.tendsto s |>.comp hk)

theorem ordinary_center_energy_limit :
    Tendsto (fun N => ordinaryEnergy (rounded 1 1 0 N) N) atTop
      (𝓝 (ordinaryCoefficient/4)) := by
  have hp : 0 < rate 1 1 := div_pos (by norm_num) drift_pos
  have he := ordinary_transition_energy_limit (rounded_cutoff hp 0)
  rw [gaussian_half (amplitude_pos (by norm_num) (by norm_num) (by norm_num)).ne',
    show ordinaryCoefficient*((1:ℝ)/2)^2 = ordinaryCoefficient/4 by ring] at he
  exact he

end Collatz.Phase
