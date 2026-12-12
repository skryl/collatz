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

theorem PeriodBounds.paired_bounds {A B C D S O h : ℝ}
    (hb : PeriodBounds A B C D S O) (hp : HasDensity Reaches h) :
    h^2/6 ≤ pairCoefficient ∧
    pairCoefficient ≤ h^2/6 + (coefficient-h^2/2)/O := by
  obtain ⟨hl,hu⟩ := hb.compare (f := fun y => mass y ^ 2) (main := (h/2)^2)
    (total := coefficient) (fun _ => sq_nonneg _) (fun y hy => by simp [hy])
    (by rw [(mass_main hp).1]) (by rw [(mass_main hp).2])
    mass_square_summable.hasSum pair_coefficient_formula
  constructor
  · linarith only [hl]
  rw [← sub_le_iff_le_add', le_div_iff₀ (by linarith only [hb.ordinary_pos])]
  linarith only [hu]

theorem paired_bounds {h : ℝ} (hp : HasDensity Reaches h) :
    h^2/6 ≤ pairCoefficient ∧
    pairCoefficient ≤ h^2/6 + (coefficient-h^2/2)/517 :=
  period_bounds.paired_bounds hp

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
