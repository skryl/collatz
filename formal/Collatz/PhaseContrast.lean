import Collatz.PhaseFibers
import Collatz.PhaseOrdinaryEnergy

/-!
# Detecting a second cycle from the contrast of two clocks

On a nonprincipal positive cycle with shortcut period d and ordinary
period e the period bounds give 13d/8 ≤ e ≤ 31d/19. Thus the difference
between twice the shortcut collision coefficient and three times its
ordinary counterpart is comparable with the shortcut collision
coefficient outside the principal component.
-/

namespace Collatz.Phase

open Finset Filter Function Topology Mean Branch Clock

theorem Cycle.period {f : ℕ → ℕ} {n d : ℕ} (h : Cycle f n d) :
    minimalPeriod f n = d := by
  have hl := h.lap.minimalPeriod_pos h.pos
  refine le_antisymm (h.lap.minimalPeriod_le h.pos) ?_
  by_contra! hu
  have he : minimalPeriod f n = 0 := h.distinct hu h.pos (isPeriodicPt_minimalPeriod f n)
  exact hl.ne' he

theorem periods_upper {n : ℕ} (hn : 0 < n) (hp : n ∈ periodicPts shortcut) :
    19 * minimalPeriod collatz n ≤ 31 * minimalPeriod shortcut n := by
  have ho := Deadline.odd_cost hn (le_of_eq (Cycle.minimal hp).lap)
  rw [period_eq hn hp]
  omega

variable {a : ℕ → ℝ} {h : ℝ}

theorem main_component (hd : ∀ m, HasDensity (Component m) (a m)) :
    componentEnergy mass 1 = a 1 ^ 2/2 ∧
    componentEnergy ordinaryMass 1 = a 1 ^ 2/3 := by
  have h₁ : least 1 = 1 := (least_one _).mpr reaches_one
  have hs := shortcut_component hd (by decide : 0 < 1)
    (mk_mem_periodicPts shortcut_one.pos shortcut_one.lap)
  have ho := ordinary_component hd (by decide : 0 < 1)
    (mk_mem_periodicPts ordinary_one.pos ordinary_one.lap)
  rw [h₁,shortcut_one.period,Nat.cast_ofNat] at hs
  rw [h₁,ordinary_one.period,Nat.cast_ofNat] at ho
  exact ⟨hs,ho⟩

theorem component_contrast {m : ℕ} (hm : m ≠ 1) :
    19 * componentEnergy mass m ≤ 31 * componentEnergy ordinaryMass m ∧
    13 * componentEnergy ordinaryMass m ≤ 8 * componentEnergy mass m := by
  by_cases hx : ∃ n, 0 < n ∧ least n = m ∧ n ∈ periodicPts shortcut
  · obtain ⟨n,hn,rfl,hp⟩ := hx
    have hy : 2 < n := by
      have h₁ : least 1 = 1 := (least_one _).mpr reaches_one
      have h₂ : least 2 = 1 := (least_shortcut 2).symm.trans h₁
      by_contra! h
      interval_cases n <;> omega
    obtain ⟨a,_,_,hd,_⟩ := component_law
    have hq := shortcut_periodic hn hp
    rw [shortcut_component hd hn hp,ordinary_component hd hn hq]
    let d : ℝ := minimalPeriod shortcut n
    let e : ℝ := minimalPeriod collatz n
    have hd' : 0 < d := Nat.cast_pos.mpr (minimalPeriod_pos_of_mem_periodicPts hp)
    have he' : 0 < e := Nat.cast_pos.mpr (minimalPeriod_pos_of_mem_periodicPts hq)
    have hl : 13*d ≤ 8*e := by unfold d e; exact_mod_cast periods_bound hn hp hy
    have hu : 19*e ≤ 31*d := by unfold d e; exact_mod_cast periods_upper hn hp
    change 19 * (a (least n)^2 / d) ≤ 31 * (a (least n)^2 / e) ∧
      13 * (a (least n)^2 / e) ≤ 8 * (a (least n)^2 / d)
    constructor
    · rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ hd' he']
      linarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg (a (least n)))]
    · rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ he' hd']
      linarith only [mul_le_mul_of_nonneg_left hl (sq_nonneg (a (least n)))]
  · simp [(component_vanish hx).1,(component_vanish hx).2]

theorem coefficient_contrast (hp : HasDensity Reaches h) :
    (2/13)*(coefficient-h^2/2) ≤ 2*coefficient - 3*ordinaryCoefficient ∧
    2*coefficient - 3*ordinaryCoefficient ≤ (5/31)*(coefficient-h^2/2) := by
  obtain ⟨a,_,ha,hd,_⟩ := component_law
  obtain rfl := tendsto_nhds_unique hp ha
  have hs := shortcut_component_sum.sub (hasSum_ite_eq 1 (a 1 ^ 2/2))
  have ho := ordinary_component_sum.sub (hasSum_ite_eq 1 (a 1 ^ 2/3))
  have hl : 13*(ordinaryCoefficient - a 1 ^ 2/3) ≤ 8*(coefficient - a 1 ^ 2/2) := by
    apply le_of_tendsto_of_tendsto' (ho.mul_left 13) (hs.mul_left 8)
    intro S
    refine sum_le_sum (fun m _ => ?_)
    by_cases hm : m = 1
    · simp [hm,(main_component hd).1,(main_component hd).2]
    simpa only [ite_eq_right hm,sub_zero] using (component_contrast hm).2
  have hu : 19*(coefficient - a 1 ^ 2/2) ≤ 31*(ordinaryCoefficient - a 1 ^ 2/3) := by
    apply le_of_tendsto_of_tendsto' (hs.mul_left 19) (ho.mul_left 31)
    intro S
    refine sum_le_sum (fun m _ => ?_)
    by_cases hm : m = 1
    · simp [hm,(main_component hd).1,(main_component hd).2]
    simpa only [ite_eq_right hm,sub_zero] using (component_contrast hm).1
  constructor <;> linarith only [hl,hu]

theorem contrast_nonneg : 0 ≤ 2*coefficient - 3*ordinaryCoefficient := by
  obtain ⟨a,_,ha,_⟩ := component_law
  linarith only [coefficient_lower ha,(coefficient_contrast ha).1]

theorem contrast_iff :
    2*coefficient = 3*ordinaryCoefficient ↔ ∀ n : ℕ, 2 < n → n ∉ periodicPts shortcut := by
  obtain ⟨a,_,ha,_⟩ := component_law
  rw [← cycles_iff ha]
  obtain ⟨hl,hu⟩ := coefficient_contrast ha
  constructor <;> intro he <;> linarith only [he,hl,hu,coefficient_lower ha]

/-- The comparison can be run using two finite logarithmic horizons. -/
noncomputable def contrast (N : ℕ) : ℝ :=
  2 * energy (5 * bits N) N - 3 * ordinaryEnergy (8 * bits N) N

theorem contrast_limit : Tendsto contrast atTop (𝓝 (2*coefficient - 3*ordinaryCoefficient)) := by
  unfold contrast
  simpa only [one_pow,mul_one] using (default_profile.energy_limit.const_mul 2).sub
    ((ordinary_late_energy_limit ordinary_linear_late).const_mul 3)

theorem contrast_limit_iff :
    Tendsto contrast atTop (𝓝 0) ↔ ∀ n : ℕ, 2 < n → n ∉ periodicPts shortcut := by
  rw [← contrast_iff,← sub_eq_zero]
  exact ⟨fun h => tendsto_nhds_unique contrast_limit h,fun h => h ▸ contrast_limit⟩

theorem contrast_center_iff :
    Tendsto (fun N => 2 * energy (rounded 1 0 0 N) N -
      3 * ordinaryEnergy (rounded 1 1 0 N) N) atTop (𝓝 0) ↔
      ∀ n : ℕ, 2 < n → n ∉ periodicPts shortcut := by
  have hl := (center_energy_limit.const_mul 2).sub (ordinary_center_energy_limit.const_mul 3)
  rw [← contrast_iff]
  constructor
  · intro h
    linarith only [tendsto_nhds_unique hl h]
  · intro h
    rw [show 2*(coefficient/4)-3*(ordinaryCoefficient/4)=0 by linarith only [h]] at hl
    exact hl

end Collatz.Phase
