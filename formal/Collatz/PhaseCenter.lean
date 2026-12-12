import Collatz.PhaseCriterion
import Collatz.PhaseCapture
import Collatz.PhaseTimed
import Collatz.ClockRounding

/-!
# Two-point test throughout the Gaussian transition

At the center the limiting collision probability equals one eighth
if and only if every positive ordinary Collatz orbit reaches one.
-/

namespace Collatz.Phase

open Filter Topology Clock Mean MeasureTheory ProbabilityTheory

private theorem gaussian_pos (s : ℝ) : 0 < gaussian 1 0 s := by
  have hv : (Clock.variance 1 0).toNNReal ≠ 0 :=
    (Real.toNNReal_pos.mpr (Clock.variance_pos
      (amplitude_pos (by norm_num) (by norm_num) (by norm_num)).ne')).ne'
  apply lt_of_le_of_ne measureReal_nonneg
  intro he
  have hm := gaussianReal_absolutelyContinuous' 0 hv
    ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp he.symm)
  rw [Real.volume_Iic] at hm
  exact ENNReal.top_ne_zero hm

theorem transition_profile {k : ℕ → ℕ} {s : ℝ}
    (hk : Tendsto (cutoff 1 0 k) atTop (𝓝 s)) :
    Profile k (gaussian 1 0 s) :=
  ⟨gaussian_pos s,fun {_ _} ht hd {_} hp j => shortcut_transition ht hd hp hk (fun _ => j),
    fun B _ ha => capture_upper B hk ha⟩

theorem transition_energy_iff {k : ℕ → ℕ} {s : ℝ}
    (hk : Tendsto (cutoff 1 0 k) atTop (𝓝 s)) :
    Tendsto (fun N => energy (k N) N) atTop (𝓝 ((gaussian 1 0 s)^2 / 2)) ↔
      Conjecture :=
  (transition_profile hk).energy_iff

theorem center_energy_iff :
    Tendsto (fun N => energy (rounded 1 0 0 N) N) atTop (𝓝 (1/8)) ↔
      Conjecture := by
  have hp : 0 < rate 1 0 := div_pos (by norm_num) drift_pos
  have he := transition_energy_iff (rounded_cutoff hp 0)
  rw [gaussian_half (amplitude_pos (by norm_num) (by norm_num) (by norm_num)).ne',
    show ((1:ℝ)/2)^2/2 = 1/8 by norm_num] at he
  exact he

end Collatz.Phase
