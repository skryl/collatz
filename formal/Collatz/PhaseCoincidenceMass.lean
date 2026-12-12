import Collatz.PhaseJointState
import Collatz.PhaseExtraCycles

/-!
# Mass on the diagonal for a single start

The diagonal coefficient is linear in component density. Each positive
cycle contributes its density divided by the ordinary period. Only the
standard cycle contributes a third of its density.
-/

namespace Collatz.Phase

open Finset Function Filter Topology Mean Branch Clock

noncomputable def diagonalMass (y : ℕ) : ℝ := pairMass (Nat.pair y y)

noncomputable def diagonalCoefficient : ℝ := ∑' y, diagonalMass y

theorem diagonal_formula (y : ℕ) :
    diagonalMass y = mass y / minimalPeriod collatz y := by
  rw [diagonalMass,pair_mass]
  by_cases h : y ∈ periodicPts collatz
  · simp [h]
  simp [h,mass_ordinary_nonperiodic h]

theorem diagonal_nonneg (y : ℕ) : 0 ≤ diagonalMass y := pair_nonneg _

theorem diagonal_summable : Summable diagonalMass :=
  pair_mass_sum.summable.comp_injective
    (show Injective (fun y => Nat.pair y y) from fun _ _ h => (Nat.pair_eq_pair.mp h).1)

theorem diagonal_formula_sum :
    HasSum (fun y => mass y / minimalPeriod collatz y) diagonalCoefficient :=
  diagonal_summable.hasSum.congr_fun (fun y => (diagonal_formula y).symm)

theorem PeriodBounds.diagonal_bounds {A B C D S O h : ℝ}
    (hb : PeriodBounds A B C D S O) (hp : HasDensity Reaches h) :
    h/3 ≤ diagonalCoefficient ∧
    diagonalCoefficient ≤ h/3 + (totalMass-h)/O := by
  obtain ⟨hl,hu⟩ := hb.compare (f := mass) (main := h/2) (total := totalMass)
    mass_nonneg (fun _ hy => hy) (mass_main hp).1 (mass_main hp).2
    mass_summable.hasSum diagonal_formula_sum
  constructor
  · linarith only [hl]
  rw [← sub_le_iff_le_add', le_div_iff₀ (by linarith only [hb.ordinary_pos])]
  linarith only [hu]

theorem diagonal_bounds {h : ℝ} (hp : HasDensity Reaches h) :
    h/3 ≤ diagonalCoefficient ∧
    diagonalCoefficient ≤ h/3 + (totalMass-h)/517 :=
  period_bounds.diagonal_bounds hp

theorem diagonal_deficit {h : ℝ} (hp : HasDensity Reaches h) :
    (514/517)*(1-h) ≤ 1 - 3*diagonalCoefficient ∧
    1 - 3*diagonalCoefficient ≤ 1-h := by
  obtain ⟨hl,hu⟩ := diagonal_bounds hp
  constructor <;> linarith only [hl,hu,total_le_one]

theorem diagonal_extra {h : ℝ} (hp : HasDensity Reaches h) :
    (514/517)*(totalMass-h) ≤ totalMass - 3*diagonalCoefficient ∧
    totalMass - 3*diagonalCoefficient ≤ totalMass-h := by
  obtain ⟨hl,hu⟩ := diagonal_bounds hp
  constructor <;> linarith only [hl,hu]

theorem three_diag_iff : 3*diagonalCoefficient = 1 ↔ Conjecture := by
  obtain ⟨h,_,_,he,hp,_⟩ := subcritical_coverage
  rw [← he]
  obtain ⟨hl,hu⟩ := diagonal_deficit hp
  constructor <;> intro h' <;> linarith only [h',hl,hu]

theorem three_diag_extra_iff :
    3*diagonalCoefficient = totalMass ↔ ∀ n : ℕ, 2 < n → n ∉ periodicPts shortcut := by
  obtain ⟨_,_,ha,_⟩ := component_law
  rw [← extra_mass_iff ha]
  obtain ⟨hl,hu⟩ := diagonal_extra ha
  constructor <;> intro h' <;> linarith only [h',hl,hu]

end Collatz.Phase
