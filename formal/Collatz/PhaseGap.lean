import Collatz.PhaseSubmass

/-!
# A finite synchronization gap

The asynchronous test allows ordinary orbits to meet by unequal
times. Compare its probability with twice the probability of a
synchronous shortcut collision at a fixed logarithmic horizon.

The limiting difference lies between one third and one times the
sum of squared exceptional component masses. Both events are
defined purely in terms of equalities of iterates.
-/

namespace Collatz.Phase

open Finset Filter Topology Function Mean Clock Branch

noncomputable def syncGap (N : ℕ) : ℝ :=
  asyncMeetingRate N - 2 * energy (5 * bits N) N

variable {a : ℕ → ℝ}

theorem sync_gap_limit (hd : ∀ m, HasDensity (Component m) (a m)) (hs : HasSum a 1) :
    Tendsto syncGap atTop (𝓝 ((∑' m, a m ^ 2) - 2*coefficient)) := by
  unfold syncGap
  simpa only [one_pow,mul_one] using
    (async_meeting_limit hd hs).sub (default_profile.energy_limit.const_mul 2)

private theorem residual_moments (hd : ∀ m, HasDensity (Component m) (a m))
    (hs : HasSum a 1) :
    ∃ p : ℕ → ℝ, (∀ m, 0 ≤ p m) ∧ (∀ m, p m ≤ a m) ∧ p 1 = 0 ∧
      HasSum p (1-a 1) ∧ (∑' m, p m ^ 2) = (∑' m, a m ^ 2) - a 1 ^ 2 := by
  let p := fun m => if m = 1 then 0 else a m
  have hp : HasSum p (1-a 1) :=
    (hs.sub (hasSum_ite_eq 1 (a 1))).congr_fun (fun m => by by_cases h : m = 1 <;> simp [p,h])
  have hq : HasSum (fun m => p m ^ 2) ((∑' m, a m ^ 2)-a 1 ^ 2) :=
    ((component_squares hd hs).hasSum.sub (hasSum_ite_eq 1 (a 1 ^ 2))).congr_fun
      (fun m => by by_cases h : m = 1 <;> simp [p,h])
  refine ⟨p,?_,?_,by simp [p],hp,hq.tsum_eq⟩
  · intro m
    unfold p
    split <;> first | exact le_rfl | exact component_nonneg hd m
  · intro m
    unfold p
    split <;> first | exact le_rfl | exact component_nonneg hd m

theorem sync_gap_estimate (hd : ∀ m, HasDensity (Component m) (a m))
    (hs : HasSum a 1) :
    let J := ∑' m, a m ^ 2
    let D := J-2*coefficient
    0 ≤ D ∧ D ≤ J-a 1 ^ 2 ∧ J-a 1 ^ 2 ≤ 3*D := by
  have hp : HasDensity Reaches (a 1) := by
    rw [show Reaches = Component 1 from funext fun n => propext (least_one n).symm]
    exact hd 1
  have hl := (component_squares hd hs).sum_le_tsum {1} (fun _ _ => sq_nonneg _)
  rw [sum_singleton] at hl
  dsimp only
  constructor
  · linarith only [hl,coefficient_components hd hs]
  constructor
  · linarith only [coefficient_lower hp]
  · linarith only [coefficient_components hd hs]

theorem sync_gap_compressed (r : ℝ) (hr : 9659067/10000000 < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ R ≥ 8, ∀ {h D : ℝ}, HasDensity Reaches h →
      Tendsto syncGap atTop (𝓝 D) →
      0 ≤ D ∧ Real.sqrt D ≤ 1-h ∧
        1-h ≤ K*r^R + Real.sqrt (3*classBound R*D) := by
  obtain ⟨K,hK,hb⟩ := submass_compressed r hr
  refine ⟨K,hK,?_⟩
  intro R hR h D hp ht
  obtain ⟨a,hs,ha,hd,_⟩ := component_law
  obtain rfl := tendsto_nhds_unique hp ha
  obtain rfl := tendsto_nhds_unique ht (sync_gap_limit hd hs)
  obtain ⟨p,hl,hu,_,hp',hq⟩ := residual_moments hd hs
  obtain ⟨h₀,h₁,h₂⟩ := sync_gap_estimate hd hs
  refine ⟨h₀,Real.sqrt_le_iff.mpr ⟨ge_of_tendsto' hp.compl (fun _ => by positivity),?_⟩,?_⟩
  · rw [← hq] at h₁
    exact h₁.trans (squares_le_mass hl hp')
  · refine (hb R hR hd hs hl hu hp').trans (add_le_add le_rfl (Real.sqrt_le_sqrt ?_))
    rw [hq]
    exact (mul_le_mul_of_nonneg_left h₂ (classBound_nonneg R)).trans_eq (by ring)

theorem sync_gap_bounds (r : ℝ) (hr : 9659067/10000000 < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ R ≥ 8, ∀ {h D : ℝ}, HasDensity Reaches h →
      Tendsto syncGap atTop (𝓝 D) →
      0 ≤ D ∧ Real.sqrt D ≤ 1-h ∧
        1-h ≤ K*r^R + Real.sqrt (3*(2:ℝ)^R*D) := by
  obtain ⟨K,hK,hb⟩ := sync_gap_compressed r hr
  refine ⟨K,hK,?_⟩
  intro R hR h D hp ht
  obtain ⟨h₁,h₂,h₃⟩ := hb R hR hp ht
  refine ⟨h₁,h₂,h₃.trans (add_le_add le_rfl (Real.sqrt_le_sqrt ?_))⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)) h₁

theorem sync_gap_iff : Tendsto syncGap atTop (𝓝 0) ↔ Conjecture := by
  obtain ⟨a,hs,ha,hd,_⟩ := component_law
  have ht := sync_gap_limit hd hs
  obtain ⟨p,hl,_,_,hp,hq⟩ := residual_moments hd hs
  obtain ⟨_,_,_,he,hv,_⟩ := subcritical_coverage
  obtain rfl := tendsto_nhds_unique hv ha
  obtain ⟨_,h₁,h₂⟩ := sync_gap_estimate hd hs
  rw [← hq] at h₁ h₂
  constructor
  · intro h
    have hx := tendsto_nhds_unique ht h
    have hz := le_antisymm (h₂.trans (by rw [hx,mul_zero])) (tsum_nonneg (fun _ => sq_nonneg _))
    exact he.mp (by linarith only [(submass_zero hl hp).mp hz])
  · intro hc
    have hz := (submass_zero hl hp).mpr (sub_eq_zero.mpr (he.mpr hc).symm)
    have hx : (∑' m, a m ^ 2)-2*coefficient = 0 := by
      linarith only [h₁,h₂,hz]
    rw [hx] at ht
    exact ht

end Collatz.Phase
