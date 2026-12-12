import Collatz.PhaseState

/-!
# Endpoint comparisons at two arbitrary times
-/

namespace Collatz.Phase

open Finset Filter Topology Clock Mean Function
open scoped Classical

/-- The two starts are independently uniform through N.
Their observation times may differ arbitrarily. -/
theorem two_times {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ k l,
      |matchRate (shortcut^[k]) (shortcut^[l]) N -
        coefficient * admitted N k * admitted N l| < ε := by
  have hf : Tendsto (fun r => ∑ y ∈ range r, mass y * mass y) atTop (𝓝 coefficient) := by
    simpa only [pow_two, coefficient] using mass_square_summable.hasSum.tendsto_sum_nat
  filter_upwards [states_uniform (show 0 < ε/3 by positivity)] with N hn
  intro k l
  exact lt_of_le_of_lt (match_approx (by positivity : 0 ≤ ε/3)
    (fun y => (hn k y).le) (fun y => (hn l y).le) (admitted_mem N l)
    mass_nonneg finite_mass_bound hf) (by linarith only [he])

theorem match_late {k l : ℕ → ℕ}
    (hk : Tendsto (cutoff 1 0 k) atTop atTop) (hl : Tendsto (cutoff 1 0 l) atTop atTop) :
    Tendsto (fun N => matchRate (shortcut^[k N]) (shortcut^[l N]) N)
      atTop (𝓝 coefficient) := by
  have hg := (gaussian_curve (amplitude_pos
    (a := 1) (b := 0) (by norm_num) (by norm_num) (by norm_num)).ne').top
  have hb : Tendsto (fun N => coefficient * admitted N (k N) * admitted N (l N))
      atTop (𝓝 coefficient) := by
    simpa only [mul_one, comp_apply, admitted, displacement, cutoff] using
      ((hg.comp hk).const_mul coefficient).mul (hg.comp hl)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [two_times (half_pos he),Metric.tendsto_nhds.mp hb _ (half_pos he)] with N hn hh
  rw [Real.dist_eq] at hh ⊢
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add (hn (k N) (l N)) hh).trans_eq (add_halves ε))

theorem match_transition {k l : ℕ → ℕ} {s t : ℝ}
    (hk : Tendsto (cutoff 1 0 k) atTop (𝓝 s)) (hl : Tendsto (cutoff 1 0 l) atTop (𝓝 t)) :
    Tendsto (fun N => matchRate (shortcut^[k N]) (shortcut^[l N]) N)
      atTop (𝓝 (coefficient * gaussian 1 0 s * gaussian 1 0 t)) := by
  have hg := (gaussian_curve (amplitude_pos
    (a := 1) (b := 0) (by norm_num) (by norm_num) (by norm_num)).ne').cont
  have hb : Tendsto (fun N => coefficient * admitted N (k N) * admitted N (l N))
      atTop (𝓝 (coefficient * gaussian 1 0 s * gaussian 1 0 t)) :=
    (((hg.tendsto s).comp hk).const_mul coefficient).mul ((hg.tendsto t).comp hl)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [two_times (half_pos he),Metric.tendsto_nhds.mp hb _ (half_pos he)] with N hn hh
  rw [Real.dist_eq] at hh ⊢
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add (hn (k N) (l N)) hh).trans_eq (add_halves ε))

end Collatz.Phase
