import Collatz.DropPeriod
import Collatz.PhaseJointGap
import Collatz.PhaseCoincidenceMass

/-!
# Phase estimates from first drops through 2²⁴

All uses of the larger certificate enter through the period comparison
below. The two-clock error is less than eight parts in a billion of the
second moment of the nonprincipal cycle weights.
-/

namespace Collatz.Drop

open Finset Filter Function Topology Mean Branch Clock Phase

variable {a : ℕ → ℝ}

theorem certificate : PeriodBounds 33452 20511 1054 1719 21565 35171 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro n hn hp
  obtain ⟨ha,hb,hc,hd,_⟩ := second_period hn hp
  dsimp only
  exact_mod_cast And.intro ha (And.intro hb (And.intro hc hd))

theorem sharp_components (hd : ∀ m, HasDensity (Component m) (a m)) (hs : HasSum a 1) :
    let s := coefficient - a 1 ^ 2/2
    let o := ordinaryCoefficient - a 1 ^ 2/3
    1054*s ≤ 1719*o ∧ 33452*o ≤ 20511*s ∧ 21565*s ≤ ∑' m, cycleWeights a m ^ 2 :=
  certificate.components hd hs

theorem sharp_contrast {h : ℝ} (hp : HasDensity Reaches h) :
    (5371/33452)*(coefficient-h^2/2) ≤ 2*coefficient-3*ordinaryCoefficient ∧
    2*coefficient-3*ordinaryCoefficient ≤ (92/573)*(coefficient-h^2/2) := by
  obtain ⟨a,hs,ha,hd,_⟩ := component_law
  obtain rfl := tendsto_nhds_unique hp ha
  obtain ⟨hl,hu,_⟩ := sharp_components hd hs
  constructor <;> linarith only [hl,hu]

theorem density_interval {h : ℝ} (hp : HasDensity Reaches h) :
    let g := 2*coefficient - 3*ordinaryCoefficient
    h^2 ∈ Set.Icc (2*coefficient - (66904/5371)*g) (2*coefficient - (573/46)*g) := by
  obtain ⟨hl,hu⟩ := sharp_contrast hp
  dsimp only
  constructor <;> linarith only [hl,hu]

theorem small_excess {h : ℝ} (hp : HasDensity Reaches h) :
    coefficient ≤ h^2/2 + (totalMass-h)^2/21565 := by
  obtain ⟨a,hs,ha,hd,_⟩ := component_law
  obtain rfl := tendsto_nhds_unique hp ha
  have hh := (sharp_components hd hs).2.2
  have hu := squares_le_mass (fun m => (cycle_nonneg hd m).1) (cycle_weights_sum hd hs)
  linarith only [hh,hu]

theorem paired_bounds {h : ℝ} (hp : HasDensity Reaches h) :
    h^2/6 ≤ pairCoefficient ∧
    pairCoefficient ≤ h^2/6 + (coefficient-h^2/2)/35171 :=
  certificate.paired_bounds hp

theorem paired_gap_error (hd : ∀ m, HasDensity (Component m) (a m)) (hs : HasSum a 1) :
    0 ≤ 6*pairCoefficient-a 1 ^ 2 ∧
      6*pairCoefficient-a 1 ^ 2 ≤ (6/758462615)*(∑' m, cycleWeights a m ^ 2) := by
  simpa only [show (21565:ℝ)*35171 = 758462615 by norm_num] using
    certificate.paired_gap_error hd hs

theorem paired_gap_estimate (hd : ∀ m, HasDensity (Component m) (a m)) (hs : HasSum a 1) :
    let J := ∑' m, a m ^ 2
    let D := J-6*pairCoefficient
    0 ≤ D ∧ D ≤ J-a 1 ^ 2 ∧ J-a 1 ^ 2 ≤ (758462615/758462609)*D := by
  simpa only [show (21565:ℝ)*35171 = 758462615 by norm_num,
    show (758462615:ℝ)-6 = 758462609 by norm_num] using
    certificate.paired_gap_estimate hd hs

theorem paired_gap_bounds (r : ℝ) (hr : 9659067/10000000 < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ R ≥ 8, ∀ {h D : ℝ}, HasDensity Reaches h →
      Tendsto pairedGap atTop (𝓝 D) →
      0 ≤ D ∧ Real.sqrt D ≤ 1-h ∧
        1-h ≤ K*r^R + Real.sqrt ((758462615/758462609)*classBound R*D) := by
  simpa only [show (21565:ℝ)*35171 = 758462615 by norm_num,
    show (758462615:ℝ)-6 = 758462609 by norm_num] using
    certificate.paired_gap_bounds r hr

theorem diagonal_bounds {h : ℝ} (hp : HasDensity Reaches h) :
    h/3 ≤ diagonalCoefficient ∧
    diagonalCoefficient ≤ h/3 + (totalMass-h)/35171 :=
  certificate.diagonal_bounds hp

theorem diagonal_deficit {h : ℝ} (hp : HasDensity Reaches h) :
    (35168/35171)*(1-h) ≤ 1 - 3*diagonalCoefficient ∧
    1 - 3*diagonalCoefficient ≤ 1-h := by
  obtain ⟨hl,hu⟩ := diagonal_bounds hp
  constructor <;> linarith only [hl,hu,total_le_one]

theorem diagonal_extra {h : ℝ} (hp : HasDensity Reaches h) :
    (35168/35171)*(totalMass-h) ≤ totalMass - 3*diagonalCoefficient ∧
    totalMass - 3*diagonalCoefficient ≤ totalMass-h := by
  obtain ⟨hl,hu⟩ := diagonal_bounds hp
  constructor <;> linarith only [hl,hu]

end Collatz.Drop
