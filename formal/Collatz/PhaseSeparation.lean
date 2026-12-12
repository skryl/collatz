import Collatz.PhasePeriodBounds
import Collatz.PhaseContrast
import Collatz.PhaseFlight

/-!
# Separating the mass of the extra cycles from escape

The exceptional periodic components have total density totalMass−h.
The denominators in their shortcut collision probabilities are at
least 317, from the finite certificate. The same certificate refines
the ratio of ordinary and shortcut probabilities.
-/

namespace Collatz.Phase

open Finset Filter Function Topology Mean Branch Clock
open scoped Classical

noncomputable def cycleWeights (a : ℕ → ℝ) (m : ℕ) : ℝ :=
  if m = 1 then 0 else if Ends m then a m else 0

variable {a : ℕ → ℝ}

private theorem ends_one : Ends 1 :=
  ⟨0,mk_mem_periodicPts shortcut_one.pos shortcut_one.lap⟩

theorem cycle_weights_sum (hd : ∀ m, HasDensity (Component m) (a m)) (hs : HasSum a 1) :
    HasSum (cycleWeights a) (totalMass - a 1) := by
  rw [show totalMass-a 1 = 1-(1-totalMass)-a 1 by ring]
  apply ((hs.sub (flight_sum hd)).sub (hasSum_ite_eq 1 (a 1))).congr_fun
  intro m
  by_cases hm : m = 1
  · simp [hm,flightWeights,cycleWeights,ends_one]
  by_cases he : Ends m <;> simp [hm,flightWeights,cycleWeights,he]

theorem cycle_weights_squares (hd : ∀ m, HasDensity (Component m) (a m)) (hs : HasSum a 1) :
    HasSum (fun m => cycleWeights a m ^ 2)
      ((∑' m, a m ^ 2) - (∑' m, flightWeights a m ^ 2) - a 1 ^ 2) := by
  have hq := component_squares hd hs
  have hl : Summable (fun m => flightWeights a m ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (by
      intro m
      by_cases he : Ends m <;> simp [he,flightWeights,sq_nonneg]) hq
  apply ((hq.hasSum.sub hl.hasSum).sub (hasSum_ite_eq 1 (a 1 ^ 2))).congr_fun
  intro m
  by_cases hm : m = 1
  · simp [hm,flightWeights,cycleWeights,ends_one]
  by_cases he : Ends m <;> simp [hm,flightWeights,cycleWeights,he]

private theorem sharp_fraction {d e u : ℝ} (hd : 0 < d) (he : 0 < e)
    (hl : 380*d < 233*e) (hu : 84*e < 137*d) (hw : 317 ≤ d) :
    84*(u^2/d) ≤ 137*(u^2/e) ∧ 380*(u^2/e) ≤ 233*(u^2/d) ∧
    317*(u^2/d) ≤ u^2 := by
  constructor
  · rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ hd he]
    linarith only [mul_le_mul_of_nonneg_left hu.le (sq_nonneg u)]
  constructor
  · rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ he hd]
    linarith only [mul_le_mul_of_nonneg_left hl.le (sq_nonneg u)]
  rw [← mul_div_assoc,div_le_iff₀ hd]
  linarith only [mul_le_mul_of_nonneg_left hw (sq_nonneg u)]

private theorem sharp_parts (hd : ∀ m, HasDensity (Component m) (a m)) (m : ℕ) :
    let s := componentEnergy mass m - if m = 1 then a 1 ^ 2/2 else 0
    let o := componentEnergy ordinaryMass m - if m = 1 then a 1 ^ 2/3 else 0
    84*s ≤ 137*o ∧ 380*o ≤ 233*s ∧ 317*s ≤ cycleWeights a m ^ 2 := by
  by_cases hm : m = 1
  · simp [hm,(main_component hd).1,(main_component hd).2,cycleWeights]
  dsimp only
  simp only [ite_eq_right hm,sub_zero]
  by_cases hx : ∃ n, 0 < n ∧ least n = m ∧ n ∈ periodicPts shortcut
  · obtain ⟨n,hn,rfl,hp⟩ := hx
    have hy : 2 < n := by
      have h₁ : least 1 = 1 := (least_one _).mpr reaches_one
      have h₂ : least 2 = 1 := (least_shortcut 2).symm.trans h₁
      by_contra! h
      interval_cases n <;> omega
    have hq := shortcut_periodic hn hp
    have he : Ends (least n) := (ends_least n).mp ⟨0,hp⟩
    rw [shortcut_component hd hn hp,ordinary_component hd hn hq,
        cycleWeights,ite_eq_right hm,ite_eq_left he]
    have hb := second_cycle_bounds hy hp
    apply sharp_fraction (Nat.cast_pos.mpr (minimalPeriod_pos_of_mem_periodicPts hp))
      (Nat.cast_pos.mpr (minimalPeriod_pos_of_mem_periodicPts hq))
    · exact_mod_cast hb.1
    · exact_mod_cast hb.2.1
    · exact_mod_cast hb.2.2.1
  · simp [(component_vanish hx).1,(component_vanish hx).2,sq_nonneg]

theorem sharp_components (hd : ∀ m, HasDensity (Component m) (a m)) (hs : HasSum a 1) :
    let s := coefficient - a 1 ^ 2/2
    let o := ordinaryCoefficient - a 1 ^ 2/3
    84*s ≤ 137*o ∧ 380*o ≤ 233*s ∧ 317*s ≤ ∑' m, cycleWeights a m ^ 2 := by
  have ht := shortcut_component_sum.sub (hasSum_ite_eq 1 (a 1 ^ 2/2))
  have ho := ordinary_component_sum.sub (hasSum_ite_eq 1 (a 1 ^ 2/3))
  dsimp only
  constructor
  · apply le_of_tendsto_of_tendsto' (ht.mul_left 84) (ho.mul_left 137)
    exact fun _ => sum_le_sum (fun m _ => (sharp_parts hd m).1)
  constructor
  · apply le_of_tendsto_of_tendsto' (ho.mul_left 380) (ht.mul_left 233)
    exact fun _ => sum_le_sum (fun m _ => (sharp_parts hd m).2.1)
  · apply le_of_tendsto_of_tendsto' (ht.mul_left 317) (cycle_weights_squares hd hs).summable.hasSum
    exact fun _ => sum_le_sum (fun m _ => (sharp_parts hd m).2.2)

theorem sharp_contrast {h : ℝ} (hp : HasDensity Reaches h) :
    (61/380)*(coefficient-h^2/2) ≤ 2*coefficient-3*ordinaryCoefficient ∧
    2*coefficient-3*ordinaryCoefficient ≤ (22/137)*(coefficient-h^2/2) := by
  obtain ⟨a,hs,ha,hd,_⟩ := component_law
  obtain rfl := tendsto_nhds_unique hp ha
  obtain ⟨hl,hu,_⟩ := sharp_components hd hs
  constructor <;> linarith only [hl,hu]

theorem density_interval {h : ℝ} (hp : HasDensity Reaches h) :
    let g := 2*coefficient - 3*ordinaryCoefficient
    h^2 ∈ Set.Icc (2*coefficient - (760/61)*g) (2*coefficient - (137/11)*g) := by
  obtain ⟨hl,hu⟩ := sharp_contrast hp
  dsimp only
  constructor <;> linarith only [hl,hu]

theorem cycle_nonneg (hd : ∀ m, HasDensity (Component m) (a m)) (m : ℕ) :
    0 ≤ cycleWeights a m ∧ cycleWeights a m ≤ a m := by
  unfold cycleWeights
  split_ifs <;> exact ⟨by first | exact le_rfl | exact component_nonneg hd m,
    by first | exact le_rfl | exact component_nonneg hd m⟩

theorem small_excess {h : ℝ} (hp : HasDensity Reaches h) :
    coefficient ≤ h^2/2 + (totalMass-h)^2/317 := by
  obtain ⟨a,hs,ha,hd,_⟩ := component_law
  obtain rfl := tendsto_nhds_unique hp ha
  have hh := (sharp_components hd hs).2.2
  have hu := squares_le_mass (fun m => (cycle_nonneg hd m).1) (cycle_weights_sum hd hs)
  linarith only [hh,hu]

end Collatz.Phase
