import Collatz.PhaseMeetings
import Collatz.ClockUniform

/-!
# First simultaneous meeting at every deadline
-/

namespace Collatz.Phase

open Finset Filter Topology Clock Mean Function
open scoped Classical

/-- Uniform limit law for two independent starts. No convergence
assumption on the normalized deadline is needed. -/
theorem uniform_energy {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ k,
      |energy k N - coefficient * (gaussian 1 0 (displacement 1 0 N k))^2| < ε := by
  have hr : 0 < rate 1 0 := div_pos (by norm_num) drift_pos
  have hc : 0 ≤ coefficient := ge_of_tendsto meeting_limit
    (Eventually.of_forall fun N => by unfold meetingRate; positivity)
  have hf : Curve (fun t => coefficient * gaussian 1 0 t ^ 2) coefficient := by
    simpa only [one_pow, mul_one] using (gaussian_curve
      (amplitude_pos (a := 1) (b := 0) (by norm_num) (by norm_num) (by norm_num)).ne').square.scale hc
  exact hf.uniform (A := fun N k => energy k N) energy_mono
    (fun _ _ => by unfold energy; positivity)
    (fun N k => energy_le_meetingRate k N) meeting_limit
    (fun x => transition_energy_limit (rounded_cutoff hr x)) he

end Collatz.Phase
