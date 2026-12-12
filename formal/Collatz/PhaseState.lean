import Collatz.PhaseUniform

/-!
# Uniform approximation to the occupation of an individual state
-/

namespace Collatz.Phase

open Finset Filter Topology Clock Mean Function
open scoped Classical

/-- The proportion of the sample at one state. -/
noncomputable def atState (N k y : ℕ) : ℝ := (count (fun n => shortcut^[k] n = y) N : ℝ) / N

noncomputable def admitted (N k : ℕ) := gaussian 1 0 (displacement 1 0 N k)

theorem admitted_mem (N k : ℕ) : admitted N k ∈ Set.Icc (0:ℝ) 1 :=
  (gaussian_curve (amplitude_pos (by norm_num) (by norm_num) (by norm_num)).ne').mem _

private theorem upper_times (P : ℕ → ℕ → ℕ → Prop)
    (hm : ∀ N k l n, k ≤ l → P N k n → P N l n) :
    ∃ L : ℕ → ℕ, Tendsto (cutoff 1 0 L) atTop atTop ∧
      ∀ N k, count (P N k) N ≤ count (P N (L N)) N := by
  have h (N : ℕ) : ∃ l ≥ 5*bits N, ∀ k, count (P N k) N ≤ count (P N l) N := by
    have hx : ∀ᶠ l in atTop, ∀ n ∈ Icc 1 N, (∃ k, P N k n) → P N l n := by
      refine (eventually_all_finset _).mpr fun n _ => ?_
      by_cases h : ∃ k, P N k n
      · obtain ⟨k,hk⟩ := h
        filter_upwards [eventually_ge_atTop k] with l hl _
        exact hm N k l n hl hk
      · exact Eventually.of_forall fun _ he => (h he).elim
    obtain ⟨l,hl,hp⟩ := ((eventually_ge_atTop (5*bits N)).and hx).exists
    exact ⟨l,hl,fun k => count_mono fun n hn hu hk => hp n (mem_Icc.mpr ⟨hn,hu⟩) ⟨k,hk⟩⟩
  choose L hl hu using h
  refine ⟨L,tendsto_atTop_mono ?_ linear_late,hu⟩
  intro N
  exact div_le_div_of_nonneg_right (sub_le_sub (Nat.cast_le.mpr (hl N)) le_rfl)
    (Real.sqrt_nonneg _)

/-- Follow the chosen phase along the same map. Once there is an agreement
it persists, allowing the uniform theorem for monotone observations. -/
private theorem follow {y : ℕ} (hy : 0 < y) (hp : y ∈ periodicPts shortcut)
    (i : ℕ → ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ k,
      |atState N k (shortcut^[k+i N] y) - mass y * admitted N k| < ε := by
  let P := fun N k n => shortcut^[k] n = shortcut^[k+i N] y
  have hm (N k l n : ℕ) (h : k ≤ l) (hn : P N k n) : P N l n := by
    unfold P at hn ⊢
    rw [← Nat.sub_add_cancel h, add_assoc, iterate_add_apply, iterate_add_apply, hn]
  let A := fun N k => (count (P N k) N : ℝ)/N
  obtain ⟨L,hl,hu⟩ := upper_times P hm
  have hf : Curve (fun t => mass y * gaussian 1 0 t) (mass y) := by
    simpa only [mul_one] using (gaussian_curve
      (amplitude_pos (a := 1) (b := 0) (by norm_num) (by norm_num) (by norm_num)).ne').scale
        (mass_nonneg y)
  have hden := (shortcut_targets hy).choose_spec.2.1
  have hr : 0 < rate 1 0 := div_pos (by norm_num) drift_pos
  refine hf.uniform (A := A) (M := fun N => A N (L N)) ?_ (fun _ _ => by
    unfold A; positivity) (fun N k => div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (hu N k)) (by positivity)) ?_ ?_ he
  · intro N k l h
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
      (count_mono fun n _ _ => hm N k l n h)) (Nat.cast_nonneg _)
  · rw [mass, dite_eq_left hy]
    exact shortcut_cycle hy (Cycle.minimal hp) hden hl (fun N => L N + i N)
  · intro x
    rw [mass, dite_eq_left hy, div_mul_eq_mul_div]
    exact shortcut_transition hy (Cycle.minimal hp) hden (rounded_cutoff hr x)
      (fun N => rounded 1 0 x N + i N)

theorem state_uniform (y : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ k,
      |atState N k y - mass y * admitted N k| < ε := by
  apply all_times
  intro k
  by_cases hy : 0 < y
  · by_cases hp : y ∈ periodicPts shortcut
    · let d := minimalPeriod shortcut y
      have hd : 0 < d := minimalPeriod_pos_of_mem_periodicPts hp
      have hc : IsPeriodicPt shortcut d y := isPeriodicPt_minimalPeriod shortcut y
      filter_upwards [follow hy hp (fun N => d - k N % d) he] with N hn
      have h := hn (k N)
      rw [add_comm (k N), iterate_add_apply, ← hc.iterate_mod_apply (k N),
        ← iterate_add_apply, Nat.sub_add_cancel (Nat.mod_lt _ hd).le, hc] at h
      exact h
    have h := Metric.tendsto_nhds.mp (shortcut_transient hp k) ε he
    simpa only [mass_eq_zero hp,zero_mul,Real.dist_eq,atState] using h
  filter_upwards with N
  have hz : anchors (fun n => shortcut^[k N] n = y) N = ∅ := by
    ext n
    simp only [mem_anchors,notMem_empty,iff_false]
    exact fun h => hy ((Bias.iter_pos h.1 _).trans_eq h.2.2)
  simp [atState,mass,hy,count,hz,he]

/-- Uniform in all states and all observation times at once.
No assumption of convergence of individual trajectories is needed. -/
theorem states_uniform {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ k y,
      |atState N k y - mass y * admitted N k| < ε := by
  obtain ⟨B,N₀,hB⟩ := tail_bound (f := shortcut) shortcut_diffuse (ε/2) (by positivity)
  have hf : ∀ᶠ N : ℕ in atTop, ∀ y ∈ range B, ∀ k,
      |atState N k y - mass y * admitted N k| < ε :=
    (eventually_all_finset _).mpr fun y _ => state_uniform y he
  filter_upwards [hf,eventually_ge_atTop N₀] with N hn hN
  intro k y
  rcases lt_or_ge y B with hy|hy
  · exact hn y (mem_range.mpr hy) k
  have hu : mass y ≤ ε/2 := by
    rw [← mul_one (mass y)]
    exact le_of_tendsto (default_profile.state y) ((eventually_ge_atTop N₀).mono
      fun M hm => hB M hm _ y hy)
  have h₁ : atState N k y ≤ ε/2 := hB N hN k y hy
  have h₂ : mass y * admitted N k ≤ ε/2 :=
    (mul_le_of_le_one_right (mass_nonneg y) (admitted_mem N k).2).trans hu
  have h₃ : 0 ≤ atState N k y := by unfold atState; positivity
  have h₄ := mul_nonneg (mass_nonneg y) (admitted_mem N k).1
  rw [abs_lt]
  constructor <;> linarith only [h₁,h₂,h₃,h₄,he]

end Collatz.Phase
