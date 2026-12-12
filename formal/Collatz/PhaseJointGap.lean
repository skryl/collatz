import Collatz.PhaseJointEnergy
import Collatz.PhaseExtraCycles

/-!
# A high-accuracy estimate of the second moment outside the main basin

Using both clocks simultaneously replaces the denominator d of the
second moment contribution by d e. The error is at most six parts
in 163889, and can arise only from an additional positive cycle.
-/

namespace Collatz.Phase

open Finset Function Filter Topology Mean Branch Clock

noncomputable def pairedGap (N : ℕ) :=
  asyncMeetingRate N - 6 * pairedEnergy (5*bits N) (8*bits N) N

variable {a : ℕ → ℝ}

theorem paired_gap_limit (hd : ∀ m, HasDensity (Component m) (a m)) (hs : HasSum a 1) :
    Tendsto pairedGap atTop (𝓝 ((∑' m, a m ^ 2) - 6*pairCoefficient)) :=
  (async_meeting_limit hd hs).sub ((paired_late linear_late ordinary_linear_late).const_mul 6)

namespace PeriodBounds

variable {A B C D S O : ℝ}

private theorem product_pos (hb : PeriodBounds A B C D S O) : 6 < S*O := by
  have h := mul_lt_mul_of_pos_left hb.ordinary_pos
    (show 0 < S by linarith only [hb.shortcut_pos])
  linarith only [h,hb.shortcut_pos]

theorem paired_gap_error (hb : PeriodBounds A B C D S O)
    (hd : ∀ m, HasDensity (Component m) (a m)) (hs : HasSum a 1) :
    0 ≤ 6*pairCoefficient-a 1 ^ 2 ∧
      6*pairCoefficient-a 1 ^ 2 ≤ (6/(S*O))*(∑' m, cycleWeights a m ^ 2) := by
  have hp : HasDensity Reaches (a 1) := by
    rw [show Reaches = Component 1 from funext fun n => propext (least_one n).symm]
    exact hd 1
  obtain ⟨hl,hu⟩ := hb.paired_bounds hp
  constructor
  · linarith only [hl]
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith only [hb.product_pos])]
  rw [← sub_le_iff_le_add', le_div_iff₀ (by linarith only [hb.ordinary_pos])] at hu
  have hw := mul_le_mul_of_nonneg_left hu (show 0 ≤ S by linarith only [hb.shortcut_pos])
  linarith only [hw,(hb.components hd hs).2.2]

theorem paired_gap_estimate (hb : PeriodBounds A B C D S O)
    (hd : ∀ m, HasDensity (Component m) (a m)) (hs : HasSum a 1) :
    let J := ∑' m, a m ^ 2
    let G := J-6*pairCoefficient
    0 ≤ G ∧ G ≤ J-a 1 ^ 2 ∧ J-a 1 ^ 2 ≤ (S*O/(S*O-6))*G := by
  obtain ⟨hl,hu⟩ := hb.paired_gap_error hd hs
  rw [(cycle_weights_squares hd hs).tsum_eq, div_mul_eq_mul_div,
    le_div_iff₀ (by linarith only [hb.product_pos])] at hu
  have he : 0 ≤ ∑' m, flightWeights a m ^ 2 := tsum_nonneg (fun _ => sq_nonneg _)
  dsimp only
  constructor
  · linarith only [paired_nonneg,(sync_gap_estimate hd hs).1]
  constructor
  · linarith only [hl]
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith only [hb.product_pos])]
  linarith only [hu,he]

theorem paired_gap_bounds (hpb : PeriodBounds A B C D S O)
    (r : ℝ) (hr : 9659067/10000000 < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ R ≥ 8, ∀ {h D : ℝ}, HasDensity Reaches h →
      Tendsto pairedGap atTop (𝓝 D) →
      0 ≤ D ∧ Real.sqrt D ≤ 1-h ∧
        1-h ≤ K*r^R + Real.sqrt ((S*O/(S*O-6))*classBound R*D) := by
  obtain ⟨K,hK,hb⟩ := submass_compressed r hr
  refine ⟨K,hK,?_⟩
  intro R hR h D hp ht
  obtain ⟨a,hs,ha,hd,_⟩ := component_law
  obtain rfl := tendsto_nhds_unique hp ha
  obtain rfl := tendsto_nhds_unique ht (paired_gap_limit hd hs)
  let p := fun m => if m = 1 then 0 else a m
  have hp' : HasSum p (1-a 1) :=
    (hs.sub (hasSum_ite_eq 1 (a 1))).congr_fun (fun m => by by_cases h : m = 1 <;> simp [p,h])
  have hq : HasSum (fun m => p m ^ 2) ((∑' m, a m ^ 2)-a 1 ^ 2) :=
    ((component_squares hd hs).hasSum.sub (hasSum_ite_eq 1 (a 1 ^ 2))).congr_fun
      (fun m => by by_cases h : m = 1 <;> simp [p,h])
  have hl (m : ℕ) : 0 ≤ p m := by
    unfold p
    split <;> first | exact le_rfl | exact component_nonneg hd m
  have hu (m : ℕ) : p m ≤ a m := by
    unfold p
    split <;> first | exact le_rfl | exact component_nonneg hd m
  obtain ⟨h₀,h₁,h₂⟩ := hpb.paired_gap_estimate hd hs
  refine ⟨h₀,Real.sqrt_le_iff.mpr ⟨ge_of_tendsto' hp.compl (fun _ => by positivity),?_⟩,?_⟩
  · rw [← hq.tsum_eq] at h₁
    exact h₁.trans (squares_le_mass hl hp')
  · refine (hb R hR hd hs hl hu hp').trans (add_le_add le_rfl (Real.sqrt_le_sqrt ?_))
    rw [hq.tsum_eq]
    exact (mul_le_mul_of_nonneg_left h₂ (classBound_nonneg R)).trans_eq (by ring)

end PeriodBounds

theorem paired_gap_error (hd : ∀ m, HasDensity (Component m) (a m)) (hs : HasSum a 1) :
    0 ≤ 6*pairCoefficient-a 1 ^ 2 ∧
      6*pairCoefficient-a 1 ^ 2 ≤ (6/163889)*(∑' m, cycleWeights a m ^ 2) := by
  simpa only [show (317:ℝ)*517 = 163889 by norm_num] using
    period_bounds.paired_gap_error hd hs

theorem paired_gap_estimate (hd : ∀ m, HasDensity (Component m) (a m)) (hs : HasSum a 1) :
    let J := ∑' m, a m ^ 2
    let D := J-6*pairCoefficient
    0 ≤ D ∧ D ≤ J-a 1 ^ 2 ∧ J-a 1 ^ 2 ≤ (163889/163883)*D := by
  simpa only [show (317:ℝ)*517 = 163889 by norm_num,
    show (163889:ℝ)-6 = 163883 by norm_num] using
    period_bounds.paired_gap_estimate hd hs

theorem paired_gap_iff : Tendsto pairedGap atTop (𝓝 0) ↔ Conjecture := by
  obtain ⟨a,hs,_,hd,_⟩ := component_law
  have h₁ := paired_gap_limit hd hs
  have h₂ := sync_gap_limit hd hs
  obtain ⟨hl,hu,_⟩ := sync_gap_estimate hd hs
  obtain ⟨hp,hq,_⟩ := paired_gap_estimate hd hs
  rw [← sync_gap_iff]
  constructor
  · intro h
    have hz : (∑' m, a m^2)-2*coefficient = 0 := by
      linarith only [tendsto_nhds_unique h₁ h,hl,paired_nonneg]
    rw [hz] at h₂
    exact h₂
  intro h
  have hz : (∑' m, a m^2)-6*pairCoefficient = 0 := by
    linarith only [tendsto_nhds_unique h₂ h,hp,hq,(sync_gap_estimate hd hs).2.2]
  rw [hz] at h₁
  exact h₁

theorem paired_gap_bounds (r : ℝ) (hr : 9659067/10000000 < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ R ≥ 8, ∀ {h D : ℝ}, HasDensity Reaches h →
      Tendsto pairedGap atTop (𝓝 D) →
      0 ≤ D ∧ Real.sqrt D ≤ 1-h ∧
        1-h ≤ K*r^R + Real.sqrt ((163889/163883)*classBound R*D) := by
  simpa only [show (317:ℝ)*517 = 163889 by norm_num,
    show (163889:ℝ)-6 = 163883 by norm_num] using
    period_bounds.paired_gap_bounds r hr

end Collatz.Phase
