import Collatz.PhaseCenter
import Collatz.PhaseEnergyBound
import Collatz.PhaseMass

/-!
# Exact limiting collision probability

All the atomic mass comes from finite cycles. The remaining mass
can be arbitrarily spread out, but its contribution to the sum of
squares is negligible. At the center of the transition the collision
probability therefore tends to one quarter of its late-time limit.
-/

namespace Collatz.Phase

open Filter Topology Finset Clock

theorem mass_square_summable : Summable (fun y => mass y ^ 2) := by
  apply summable_of_sum_range_le (c := 2) (fun _ => sq_nonneg _)
  intro B
  have hm := default_profile.truncated B
  rw [one_pow,mul_one] at hm
  apply le_of_tendsto hm
  filter_upwards [eventually_ge_atTop (1:ℕ)] with N hn
  have hb := energy_truncate (k := 5*bits N) (N := N) (B := B) (show (0:ℝ) ≤ 1 by norm_num)
    (fun _ _ => (div_le_one (Nat.cast_pos.mpr hn)).mpr
      (Nat.cast_le.mpr (Collatz.count_le _ _)))
  linarith only [(abs_le.mp hb).1,energy_le_one (5*bits N) N]

theorem Profile.energy_limit {k : ℕ → ℕ} {G : ℝ} (hg : Profile k G) :
    Tendsto (fun N => energy (k N) N) atTop (𝓝 (coefficient * G^2)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨B,N₀,ht⟩ := tail_bound (f := shortcut) shortcut_diffuse (ε/4) (by positivity)
  have hsum := mass_square_summable.hasSum.tendsto_sum_nat.mul_const (G^2)
  obtain ⟨b,hb,hb'⟩ := ((eventually_ge_atTop B).and
    (Metric.tendsto_nhds.mp hsum (ε/4) (by positivity))).exists
  filter_upwards [eventually_ge_atTop N₀,
    Metric.tendsto_nhds.mp (hg.truncated b) (ε/4) (by positivity)] with N hN hv
  have hu := energy_truncate (k := k N) (N := N) (B := b) (show 0 ≤ ε/4 by positivity)
    (fun y hy => ht N hN (k N) y (hb.trans hy))
  rw [Real.dist_eq,abs_lt] at hb' hv
  rw [Real.dist_eq,coefficient,abs_lt]
  constructor <;> linarith only [hε,hb'.1,hb'.2,hv.1,hv.2,(abs_le.mp hu).1,(abs_le.mp hu).2]

theorem late_energy_limit {k : ℕ → ℕ} (hk : Tendsto (cutoff 1 0 k) atTop atTop) :
    Tendsto (fun N => energy (k N) N) atTop (𝓝 coefficient) := by
  simpa only [one_pow,mul_one] using (late_profile hk).energy_limit

theorem transition_energy_limit {k : ℕ → ℕ} {s : ℝ}
    (hk : Tendsto (cutoff 1 0 k) atTop (𝓝 s)) :
    Tendsto (fun N => energy (k N) N) atTop (𝓝 (coefficient * (gaussian 1 0 s)^2)) :=
  (transition_profile hk).energy_limit

theorem center_energy_limit :
    Tendsto (fun N => energy (rounded 1 0 0 N) N) atTop (𝓝 (coefficient/4)) := by
  have hp : 0 < rate 1 0 := div_pos (by norm_num) drift_pos
  have he := transition_energy_limit (rounded_cutoff hp 0)
  rw [gaussian_half (amplitude_pos (by norm_num) (by norm_num) (by norm_num)).ne',
    show coefficient*((1:ℝ)/2)^2 = coefficient/4 by ring] at he
  exact he

theorem coefficient_iff : coefficient = 1/2 ↔ Conjecture := by
  rw [← default_profile.energy_iff]
  have hl : Tendsto (fun N => energy (5*bits N) N) atTop (𝓝 coefficient) := by
    simpa using default_profile.energy_limit
  rw [one_pow]
  exact ⟨fun h => h ▸ hl, fun h => tendsto_nhds_unique hl h⟩

end Collatz.Phase
