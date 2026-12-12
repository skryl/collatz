import Collatz.PhaseJointState

/-!
# Simultaneous equality of independent pairs on both maps

Both clock comparisons use the same two initial integers. At late
times a cycle with shortcut period d and ordinary period e contributes
its squared density divided by d e. In particular the conditional
probability of ordinary agreement given shortcut agreement is at
most one third, with equality exactly when there are no extra cycles.
-/

namespace Collatz.Phase

open Finset Function Filter Topology Mean Branch Clock

noncomputable def pairedEnergy (k l N : ℕ) : ℝ := matchRate (paired k l) (paired k l) N

theorem paired_energy_count (k l N : ℕ) : pairedEnergy k l N =
    ((((Icc 1 N ×ˢ Icc 1 N).filter (fun z : ℕ × ℕ =>
      shortcut^[k] z.1 = shortcut^[k] z.2 ∧ collatz^[l] z.1 = collatz^[l] z.2)).card : ℝ)/N^2) := by
  simp only [pairedEnergy,matchRate,matching,paired,Nat.pair_eq_pair]

theorem paired_late {k l : ℕ → ℕ} (hk : Tendsto (cutoff 1 0 k) atTop atTop)
    (hl : Tendsto (cutoff 1 1 l) atTop atTop) :
    Tendsto (fun N => pairedEnergy (k N) (l N) N) atTop (𝓝 pairCoefficient) := by
  have ht : Tendsto (fun N => pairAdmitted N (k N) (l N)) atTop (𝓝 1) := by
    have ha : Curve (gaussian 1 0) 1 :=
      gaussian_curve (amplitude_pos (by norm_num) (by norm_num) (by norm_num)).ne'
    have hb : Curve (gaussian 1 1) 1 :=
      gaussian_curve (amplitude_pos (by norm_num) (by norm_num) (by norm_num)).ne'
    unfold pairAdmitted
    simpa only [min_self,admitted,ordinaryAdmitted,displacement,cutoff,Function.comp_def] using (ha.top.comp hk).min (hb.top.comp hl)
  have he : Tendsto (fun N => pairedEnergy (k N) (l N) N -
      pairCoefficient * pairAdmitted N (k N) (l N) * pairAdmitted N (k N) (l N))
      atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [paired_match_uniform hε] with N hN
    rw [Real.dist_eq,sub_zero]
    exact hN _ _ _ _
  simpa only [zero_add,mul_one,sub_add_cancel] using he.add ((ht.const_mul pairCoefficient).mul ht)

private theorem separate_pair {h : ℝ} (hp : HasDensity Reaches h) (y : ℕ) :
    let u := mass y^2 / minimalPeriod collatz y -
      (if y = 1 then h^2/12 else 0) - (if y = 2 then h^2/12 else 0)
    let v := mass y^2 - (if y = 1 then h^2/4 else 0) - (if y = 2 then h^2/4 else 0)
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
  refine ⟨by positivity,?_⟩
  by_cases hu : y ∈ periodicPts shortcut
  · have hl : (517:ℝ) ≤ minimalPeriod collatz y :=
      by exact_mod_cast (second_cycle_bounds hy hu).2.2.2
    rw [← mul_div_assoc,div_le_iff₀ (by linarith only [hl])]
    linarith only [mul_le_mul_of_nonneg_left hl (sq_nonneg (mass y))]
  simp [mass_eq_zero hu]

theorem paired_bounds {h : ℝ} (hp : HasDensity Reaches h) :
    h^2/6 ≤ pairCoefficient ∧
    pairCoefficient ≤ h^2/6 + (coefficient-h^2/2)/517 := by
  have hs := (pair_coefficient_formula.sub (hasSum_ite_eq 1 (h^2/12))).sub
    (hasSum_ite_eq 2 (h^2/12))
  have ht : HasSum (fun y => mass y ^ 2) coefficient := mass_square_summable.hasSum
  have ho := (ht.sub (hasSum_ite_eq 1 (h^2/4))).sub (hasSum_ite_eq 2 (h^2/4))
  have hl : 0 ≤ pairCoefficient-h^2/12-h^2/12 :=
    ge_of_tendsto' hs (fun _ => sum_nonneg (fun y _ => (separate_pair hp y).1))
  have hu : 517*(pairCoefficient-h^2/12-h^2/12) ≤ coefficient-h^2/4-h^2/4 :=
    le_of_tendsto_of_tendsto' (hs.mul_left 517) ho (fun _ =>
      sum_le_sum (fun y _ => (separate_pair hp y).2))
  constructor <;> linarith only [hl,hu]

theorem paired_nonneg : 0 ≤ coefficient - 3*pairCoefficient := by
  obtain ⟨_,_,ha,_⟩ := component_law
  linarith only [coefficient_lower ha,(paired_bounds ha).2]

theorem paired_iff :
    coefficient = 3*pairCoefficient ↔ ∀ n : ℕ, 2 < n → n ∉ periodicPts shortcut := by
  obtain ⟨_,_,ha,_⟩ := component_law
  rw [← cycles_iff ha]
  obtain ⟨hl,hu⟩ := paired_bounds ha
  constructor <;> intro he <;> linarith only [he,hl,hu,coefficient_lower ha]

theorem paired_late_iff {k l : ℕ → ℕ} (hk : Tendsto (cutoff 1 0 k) atTop atTop)
    (hl : Tendsto (cutoff 1 1 l) atTop atTop) :
    Tendsto (fun N => energy (k N) N - 3 * pairedEnergy (k N) (l N) N) atTop (𝓝 0) ↔
    ∀ n : ℕ, 2 < n → n ∉ periodicPts shortcut := by
  have ht := (late_energy_limit hk).sub ((paired_late hk hl).const_mul 3)
  rw [← paired_iff,← sub_eq_zero]
  exact ⟨fun h => tendsto_nhds_unique ht h,fun h => h ▸ ht⟩

end Collatz.Phase
