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

/-- A certificate for the two periods on every nonprincipal positive cycle.
S and O are lower bounds on their sizes. The other parameters compare them. -/
structure PeriodBounds (A B C D S O : ℝ) : Prop where
  shortcut_pos : 2 < S
  ordinary_pos : 3 < O
  apply : ∀ {n : ℕ}, 2 < n → n ∈ periodicPts shortcut →
    let d : ℝ := minimalPeriod shortcut n
    let e : ℝ := minimalPeriod collatz n
    A*d < B*e ∧ C*e < D*d ∧ S ≤ d ∧ O ≤ e

theorem period_bounds : PeriodBounds 380 233 84 137 317 517 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro n hn hp
  have hw := second_cycle_bounds hn hp
  dsimp only at hw ⊢
  exact_mod_cast hw

namespace PeriodBounds

variable {A B C D S O : ℝ}

private theorem sharp_fraction {d e u : ℝ} (hd : 0 < d) (he : 0 < e)
    (hl : A*d < B*e) (hu : C*e < D*d) (hw : S ≤ d) :
    C*(u^2/d) ≤ D*(u^2/e) ∧ A*(u^2/e) ≤ B*(u^2/d) ∧
    S*(u^2/d) ≤ u^2 := by
  constructor
  · rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ hd he]
    linarith only [mul_le_mul_of_nonneg_left hu.le (sq_nonneg u)]
  constructor
  · rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ he hd]
    linarith only [mul_le_mul_of_nonneg_left hl.le (sq_nonneg u)]
  rw [← mul_div_assoc,div_le_iff₀ hd]
  linarith only [mul_le_mul_of_nonneg_left hw (sq_nonneg u)]

private theorem sharp_parts (hb : PeriodBounds A B C D S O)
    (hd : ∀ m, HasDensity (Component m) (a m)) (m : ℕ) :
    let s := componentEnergy mass m - if m = 1 then a 1 ^ 2/2 else 0
    let o := componentEnergy ordinaryMass m - if m = 1 then a 1 ^ 2/3 else 0
    C*s ≤ D*o ∧ A*o ≤ B*s ∧ S*s ≤ cycleWeights a m ^ 2 := by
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
    have hw := hb.apply hy hp
    apply sharp_fraction (Nat.cast_pos.mpr (minimalPeriod_pos_of_mem_periodicPts hp))
      (Nat.cast_pos.mpr (minimalPeriod_pos_of_mem_periodicPts hq))
    · exact hw.1
    · exact hw.2.1
    · exact hw.2.2.1
  · simp [(component_vanish hx).1,(component_vanish hx).2,sq_nonneg]

theorem components (hb : PeriodBounds A B C D S O)
    (hd : ∀ m, HasDensity (Component m) (a m)) (hs : HasSum a 1) :
    let s := coefficient - a 1 ^ 2/2
    let o := ordinaryCoefficient - a 1 ^ 2/3
    C*s ≤ D*o ∧ A*o ≤ B*s ∧ S*s ≤ ∑' m, cycleWeights a m ^ 2 := by
  have ht := shortcut_component_sum.sub (hasSum_ite_eq 1 (a 1 ^ 2/2))
  have ho := ordinary_component_sum.sub (hasSum_ite_eq 1 (a 1 ^ 2/3))
  dsimp only
  constructor
  · apply le_of_tendsto_of_tendsto' (ht.mul_left C) (ho.mul_left D)
    exact fun _ => sum_le_sum (fun m _ => (sharp_parts hb hd m).1)
  constructor
  · apply le_of_tendsto_of_tendsto' (ho.mul_left A) (ht.mul_left B)
    exact fun _ => sum_le_sum (fun m _ => (sharp_parts hb hd m).2.1)
  · apply le_of_tendsto_of_tendsto' (ht.mul_left S) (cycle_weights_squares hd hs).summable.hasSum
    exact fun _ => sum_le_sum (fun m _ => (sharp_parts hb hd m).2.2)

/-- Remove the two terms belonging to the main cycle, then divide each
remaining term by its ordinary period. Applies to masses and squares. -/
theorem compare (hb : PeriodBounds A B C D S O)
    {f : ℕ → ℝ} {main total score : ℝ}
    (hn : ∀ y, 0 ≤ f y) (hz : ∀ y, mass y = 0 → f y = 0)
    (h₁ : f 1 = main) (h₂ : f 2 = main)
    (ht : HasSum f total)
    (hs : HasSum (fun y => f y / minimalPeriod collatz y) score) :
    0 ≤ score-2*main/3 ∧ O*(score-2*main/3) ≤ total-2*main := by
  have hi := ordinary_one.period
  have hj : minimalPeriod collatz 2 = 3 :=
    (minimalPeriod_apply_iterate (mk_mem_periodicPts ordinary_one.pos ordinary_one.lap) 2).trans hi
  have h (y : ℕ) :
      let u := f y / minimalPeriod collatz y -
        (if y = 1 then main/3 else 0) - (if y = 2 then main/3 else 0)
      let v := f y - (if y = 1 then main else 0) - (if y = 2 then main else 0)
      0 ≤ u ∧ O*u ≤ v := by
    rcases le_or_gt y 2 with hy|hy
    · interval_cases y <;> norm_num [h₁,h₂,hi,hj,hz 0 (by simp [mass])]
    have he : y ≠ 1 := by omega
    simp only [ite_eq_right hy.ne',ite_eq_right he,sub_zero]
    refine ⟨div_nonneg (hn y) (Nat.cast_nonneg _),?_⟩
    by_cases hu : y ∈ periodicPts shortcut
    · have hl := (hb.apply hy hu).2.2.2
      rw [← mul_div_assoc,div_le_iff₀ (by linarith only [hl,hb.ordinary_pos])]
      linarith only [mul_le_mul_of_nonneg_left hl (hn y)]
    simp [hz _ (mass_eq_zero hu)]
  have hs' := (hs.sub (hasSum_ite_eq 1 (main/3))).sub (hasSum_ite_eq 2 (main/3))
  have ht' := (ht.sub (hasSum_ite_eq 1 main)).sub (hasSum_ite_eq 2 main)
  rw [show score-2*main/3 = score-main/3-main/3 by ring,
      show total-2*main = total-main-main by ring]
  exact ⟨ge_of_tendsto' hs' (fun _ => sum_nonneg (fun y _ => (h y).1)),
    le_of_tendsto_of_tendsto' (hs'.mul_left O) ht'
      (fun _ => sum_le_sum (fun y _ => (h y).2))⟩

end PeriodBounds

theorem sharp_components (hd : ∀ m, HasDensity (Component m) (a m)) (hs : HasSum a 1) :
    let s := coefficient - a 1 ^ 2/2
    let o := ordinaryCoefficient - a 1 ^ 2/3
    84*s ≤ 137*o ∧ 380*o ≤ 233*s ∧ 317*s ≤ ∑' m, cycleWeights a m ^ 2 :=
  period_bounds.components hd hs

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
