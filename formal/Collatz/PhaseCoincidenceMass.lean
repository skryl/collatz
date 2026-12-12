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

private theorem separate_diagonal {h : ℝ} (hp : HasDensity Reaches h) (y : ℕ) :
    let u := mass y / minimalPeriod collatz y -
      (if y = 1 then h/6 else 0) - (if y = 2 then h/6 else 0)
    let v := mass y - (if y = 1 then h/2 else 0) - (if y = 2 then h/2 else 0)
    0 ≤ u ∧ 517*u ≤ v := by
  have h₁ := ordinary_one.period
  have h₂ : minimalPeriod collatz 2 = 3 :=
    (minimalPeriod_apply_iterate (mk_mem_periodicPts ordinary_one.pos ordinary_one.lap) 2).trans h₁
  rcases le_or_gt y 2 with hy|hy
  · interval_cases y <;>
      norm_num [(mass_main hp).1,(mass_main hp).2,h₁,h₂,show mass 0 = 0 by simp [mass]]
      <;> constructor <;> linarith
  have he : y ≠ 1 := by omega
  simp only [ite_eq_right hy.ne',ite_eq_right he,sub_zero]
  refine ⟨div_nonneg (mass_nonneg _) (Nat.cast_nonneg _),?_⟩
  by_cases hu : y ∈ periodicPts shortcut
  · have hl : (517:ℝ) ≤ minimalPeriod collatz y :=
      by exact_mod_cast (second_cycle_bounds hy hu).2.2.2
    rw [← mul_div_assoc,div_le_iff₀ (by linarith only [hl])]
    linarith only [mul_le_mul_of_nonneg_left hl (mass_nonneg y)]
  simp [mass_eq_zero hu]

theorem diagonal_bounds {h : ℝ} (hp : HasDensity Reaches h) :
    h/3 ≤ diagonalCoefficient ∧
    diagonalCoefficient ≤ h/3 + (totalMass-h)/517 := by
  have hs := (diagonal_formula_sum.sub (hasSum_ite_eq 1 (h/6))).sub
    (hasSum_ite_eq 2 (h/6))
  have ht : HasSum (fun y => mass y) totalMass := mass_summable.hasSum
  have ho := (ht.sub (hasSum_ite_eq 1 (h/2))).sub (hasSum_ite_eq 2 (h/2))
  have hl : 0 ≤ diagonalCoefficient-h/6-h/6 :=
    ge_of_tendsto' hs (fun _ => sum_nonneg (fun y _ => (separate_diagonal hp y).1))
  have hu : 517*(diagonalCoefficient-h/6-h/6) ≤ totalMass-h/2-h/2 :=
    le_of_tendsto_of_tendsto' (hs.mul_left 517) ho (fun _ =>
      sum_le_sum (fun y _ => (separate_diagonal hp y).2))
  constructor <;> linarith only [hl,hu]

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
