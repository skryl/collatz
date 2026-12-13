import ComponentDensity.Delivery
import CollatzPosDens.Main.EndpointNotThreeDvd

/-!
# The upstream proof enters here

Only the proved endpoint theorem is imported. Its accelerated estimate
can be discarded. Its ordinary estimate supplies the logarithmic clock
for every subsequent transfer.
-/
namespace Collatz

open Finset
open scoped Classical

theorem odd_log_count {t : ℕ} (ht : t%3≠0) (X : ℕ) :
    ⌊collatzDensityDep t * X⌋₊ ≤ tally (fun n => n%2=1 ∧ LogHit t n) 0 X := by
  have hu : ¬3 ∣ t := fun h => ht (Nat.mod_eq_zero_of_dvd h)
  refine le_trans (positive_density_collatz_and_collatzAccel_reaches_of_not_three_dvd hu X)
    (odd_fast_count t X _ ?_)
  intro n hn
  exact ⟨hn.1,hn.2.1⟩

theorem log_unit_targets {t : ℕ} (ht : t%3≠0) :
    Annular (fun z => z%3≠0 ∧ LogHit t z) :=
  unit_targets (by omega) (lower_of_floor (endpoint_constant_pos (t := t) (by omega))
    (odd_log_count ht))

end Collatz
