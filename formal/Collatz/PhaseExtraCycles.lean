import Collatz.PhaseSeparation
import Collatz.PhaseAliasing

/-!
# An anonymous event measuring the extra cycles

Require an asynchronous intersection, a visible repeat in the first
trajectory, and a failure to align the two shortcut trajectories with
either of two neighboring offsets. The large lower bound on the period
makes the limiting probability close to the full second moment of the
additional periodic components.
-/

namespace Collatz.Phase

open Finset Filter Function Topology Mean Branch Clock

theorem ordinary_cycles_iff :
    (∀ n : ℕ, 0 < n → n ∈ periodicPts collatz → n = 1 ∨ n = 2 ∨ n = 4) ↔
    ∀ n : ℕ, 2 < n → n ∉ periodicPts shortcut := by
  constructor
  · intro h n hn hp
    have hf := other_disjoint hn (Cycle.minimal hp) n ⟨0,rfl⟩
    rcases h n (by omega) (shortcut_periodic (by omega) hp) with he|he|he
    · omega
    · omega
    · subst n
      exact hf ⟨2,rfl⟩
  · intro h n hn hp
    obtain ⟨y,hy,hl,hu⟩ := shortcut_representative hn hp
    have hl' : least 1 = least n := by
      rw [← hl]
      have hy' : y ≤ 2 := le_of_not_gt (fun hx => h y hx hu)
      interval_cases y
      · rfl
      exact least_shortcut 2
    obtain ⟨i,hi⟩ := (ordinary_basin hp 1).mpr hl'
    have he := (ordinary_one.lap.iterate_mod_apply i).trans hi
    have hm := Nat.mod_lt i (by decide : 0 < 3)
    interval_cases i%3
    · exact Or.inl he.symm
    · exact Or.inr (Or.inr he.symm)
    · exact Or.inr (Or.inl he.symm)

theorem extra_mass_iff {h : ℝ} (hp : HasDensity Reaches h) :
    totalMass = h ↔ ∀ n : ℕ, 2 < n → n ∉ periodicPts shortcut := by
  constructor
  · intro he
    apply (cycles_iff hp).mp
    apply le_antisymm _ (coefficient_lower hp)
    simpa [he] using small_excess hp
  intro h
  have hz (n : ℕ) (hn : n ∉ ({1,2} : Finset ℕ)) : mass n = 0 := by
    by_cases he : n = 0
    · simp [he,mass]
    simp only [mem_insert,mem_singleton,not_or] at hn
    exact mass_eq_zero (h _ (by omega))
  rw [totalMass,tsum_eq_sum hz,sum_insert (by simp),sum_singleton,
    (mass_main hp).1,(mass_main hp).2]
  ring

variable {a : ℕ → ℝ}

theorem cycle_rate_limit (hd : ∀ m, HasDensity (Component m) (a m)) (hs : HasSum a 1) :
    Tendsto cycleRate atTop
      (𝓝 ((∑' m, cycleWeights a m ^ 2) - 2*(coefficient-a 1 ^ 2/2))) := by
  have ht := cycle_reduce.add ((sync_gap_limit hd hs).sub (flight_limit hd hs))
  rw [(cycle_weights_squares hd hs).tsum_eq]
  have hh : 0 + ((∑' m, a m ^ 2) - 2*coefficient - ∑' m, flightWeights a m ^ 2) =
      (∑' m, a m ^ 2) - (∑' m, flightWeights a m ^ 2) - a 1 ^ 2 -
      2*(coefficient-a 1 ^ 2/2) := by ring
  rw [hh] at ht
  exact ht.congr (fun N => sub_add_cancel _ _)

theorem cycle_accuracy {E : ℝ} (hd : ∀ m, HasDensity (Component m) (a m))
    (hs : HasSum a 1) (ht : Tendsto cycleRate atTop (𝓝 E)) :
    0 ≤ E ∧ E ≤ (∑' m, cycleWeights a m ^ 2) ∧
      (∑' m, cycleWeights a m ^ 2) ≤ (317/315)*E := by
  have hp : HasDensity Reaches (a 1) := by
    rw [show Reaches = Component 1 from funext fun n => propext (least_one n).symm]
    exact hd 1
  have hv := tendsto_nhds_unique ht (cycle_rate_limit hd hs)
  have hu := (sharp_components hd hs).2.2
  have hl := coefficient_lower hp
  refine ⟨ge_of_tendsto' ht (fun _ => by unfold cycleRate; positivity),?_,?_⟩
  · linarith only [hv,hl]
  · linarith only [hv,hu]

theorem cycle_bounds (r : ℝ) (hr : 9659067/10000000 < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ R ≥ 8, ∀ {h E : ℝ},
      HasDensity Reaches h → Tendsto cycleRate atTop (𝓝 E) →
      0 ≤ E ∧ Real.sqrt E ≤ totalMass-h ∧
      totalMass-h ≤ K*r^R + Real.sqrt ((317/315)*classBound R*E) := by
  obtain ⟨K,hK,hb⟩ := submass_compressed r hr
  refine ⟨K,hK,?_⟩
  intro R hR h E hp ht
  obtain ⟨a,hs,ha,hd,_⟩ := component_law
  obtain rfl := tendsto_nhds_unique hp ha
  have hp' := cycle_weights_sum hd hs
  have hl := fun i => (cycle_nonneg hd i).1
  have hu := fun i => (cycle_nonneg hd i).2
  obtain ⟨h₀,h₁,h₂⟩ := cycle_accuracy hd hs ht
  refine ⟨h₀,Real.sqrt_le_iff.mpr ⟨?_,h₁.trans (squares_le_mass hl hp')⟩,?_⟩
  · rw [← hp'.tsum_eq]
    exact tsum_nonneg hl
  refine (hb R hR hd hs hl hu hp').trans (add_le_add le_rfl (Real.sqrt_le_sqrt ?_))
  exact (mul_le_mul_of_nonneg_left h₂ (classBound_nonneg R)).trans_eq (by ring)

theorem cycle_rate_iff :
    Tendsto cycleRate atTop (𝓝 0) ↔ ∀ n : ℕ, 2 < n → n ∉ periodicPts shortcut := by
  obtain ⟨a,hs,ha,hd,_⟩ := component_law
  have hh := cycle_rate_limit hd hs
  have hu := cycle_accuracy hd hs hh
  have hz := submass_zero (fun m => (cycle_nonneg hd m).1) (cycle_weights_sum hd hs)
  rw [← extra_mass_iff ha,← sub_eq_zero,← hz]
  constructor
  · intro h
    apply le_antisymm _ (tsum_nonneg (fun _ => sq_nonneg _))
    linarith only [(cycle_accuracy hd hs h).2.2]
  intro h
  have he : (∑' m, cycleWeights a m ^ 2) - 2*(coefficient-a 1 ^ 2/2) = 0 := by
    linarith only [h,hu.1,hu.2.1]
  rw [he] at hh
  exact hh

theorem cycle_and_flight :
    Tendsto cycleRate atTop (𝓝 0) ∧ Tendsto flightRate atTop (𝓝 0) ↔ Conjecture := by
  rw [cycle_rate_iff,flight_iff]
  obtain ⟨h,_,_,he,hp,_⟩ := subcritical_coverage
  rw [← extra_mass_iff hp,← no_escape_iff,← he]
  constructor
  · rintro ⟨h₁,h₂⟩
    exact h₁.symm.trans h₂
  intro hh
  have ho : ∀ n : ℕ, 0 < n → Ends n := by
    intro n hn
    obtain ⟨i,hi⟩ := (reaches_iff_shortcut n).mp (he.mp hh n hn)
    exact ⟨i,hi.symm ▸ mk_mem_periodicPts shortcut_one.pos shortcut_one.lap⟩
  exact ⟨(no_escape_iff.mpr ho).trans hh.symm,no_escape_iff.mpr ho⟩

theorem sharp_gap_estimate (hd : ∀ m, HasDensity (Component m) (a m)) (hs : HasSum a 1) :
    let J := ∑' m, a m ^ 2
    let D := J-2*coefficient
    0 ≤ D ∧ D ≤ J-a 1 ^ 2 ∧ J-a 1 ^ 2 ≤ (317/315)*D := by
  obtain ⟨h₀,h₁,_⟩ := sync_gap_estimate hd hs
  refine ⟨h₀,h₁,?_⟩
  have hh := (sharp_components hd hs).2.2
  rw [(cycle_weights_squares hd hs).tsum_eq] at hh
  have he : 0 ≤ ∑' m, flightWeights a m ^ 2 := tsum_nonneg (fun _ => sq_nonneg _)
  linarith only [hh,he]

theorem sharp_gap_bounds (r : ℝ) (hr : 9659067/10000000 < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ R ≥ 8, ∀ {h D : ℝ}, HasDensity Reaches h →
      Tendsto syncGap atTop (𝓝 D) →
      0 ≤ D ∧ Real.sqrt D ≤ 1-h ∧
        1-h ≤ K*r^R + Real.sqrt ((317/315)*classBound R*D) := by
  obtain ⟨K,hK,hb⟩ := submass_compressed r hr
  refine ⟨K,hK,?_⟩
  intro R hR h D hp ht
  obtain ⟨a,hs,ha,hd,_⟩ := component_law
  obtain rfl := tendsto_nhds_unique hp ha
  obtain rfl := tendsto_nhds_unique ht (sync_gap_limit hd hs)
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
  obtain ⟨h₀,h₁,h₂⟩ := sharp_gap_estimate hd hs
  refine ⟨h₀,Real.sqrt_le_iff.mpr ⟨ge_of_tendsto' hp.compl (fun _ => by positivity),?_⟩,?_⟩
  · rw [← hq.tsum_eq] at h₁
    exact h₁.trans (squares_le_mass hl hp')
  · refine (hb R hR hd hs hl hu hp').trans (add_le_add le_rfl (Real.sqrt_le_sqrt ?_))
    rw [hq.tsum_eq]
    exact (mul_le_mul_of_nonneg_left h₂ (classBound_nonneg R)).trans_eq (by ring)

end Collatz.Phase
