import Collatz.HarmonicBound
import Collatz.HarmonicMixture

/-!
# Exact component contributions to the harmonic parity statistic
-/

namespace Collatz.Harmonic

open Finset Filter Topology Collatz.Clock Collatz.Mean
open scoped Classical

open Collatz.Branch

/-- One common representative (the least positive member) per component.
No limiting frequency on any individual orbit is assumed. -/
theorem exact_law {a : ℕ → ℝ} (hs : HasSum a 1)
    (hd : ∀ z, HasDensity (Component z) (a z)) :
    Tendsto (fun m => bias m - constant * ∑' z, a z * f m z) atTop (𝓝 0) := by
  have hc := constant_pos
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  let r := (ε/3)/constant
  have hr : 0 < r := by unfold r; positivity
  have hr' : constant*r = ε/3 := mul_div_cancel₀ _ hc.ne'
  obtain ⟨A,ha,hA⟩ := ((identity _ (by positivity : 0 < ε/3)).and
    (mixture hs hd r hr)).exists
  filter_upwards [ha] with m hm
  have hh := abs_le.mp (hA m)
  rw [Real.dist_eq, sub_zero, abs_lt]
  rw [abs_le] at hm
  constructor <;>
    linarith only [he,hm.1,hm.2,mul_le_mul_of_nonneg_left hh.1 hc.le,
      mul_le_mul_of_nonneg_left hh.2 hc.le,hr']

theorem component_formula :
    ∃ a : ℕ → ℝ, HasSum a 1 ∧ HasDensity Reaches (a 1) ∧
      (∀ z, HasDensity (Component z) (a z)) ∧ (∀ z, 0 < a z ↔ 0 < z ∧ least z = z) ∧
      (∀ m, Summable (fun z => a z * f m z)) ∧
      Tendsto (fun m => bias m - constant * ∑' z, a z * f m z) atTop (𝓝 0) := by
  obtain ⟨a,hs,h,hd,hp⟩ := component_law
  exact ⟨a,hs,h,hd,hp,fun m => component_summable hs hd (f m) (f_bound m),exact_law hs hd⟩

end Collatz.Harmonic
