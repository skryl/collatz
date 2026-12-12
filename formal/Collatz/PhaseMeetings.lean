import Collatz.PhaseCycles

/-!
# Synchronous meetings at arbitrary times
-/

namespace Collatz.Phase

open Finset Filter Topology Clock Mean Function
open scoped Classical

/-- Ordered pairs that meet at equal times, allowing an arbitrary wait. -/
noncomputable def meetings (N : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 N ×ˢ Icc 1 N).filter fun p => ∃ k : ℕ, shortcut^[k] p.1 = shortcut^[k] p.2

noncomputable def meetingRate (N : ℕ) : ℝ := ((meetings N).card : ℝ) / (N:ℝ)^2

theorem collisions_mono (N : ℕ) {k l : ℕ} (h : k ≤ l) :
    collisions k N ⊆ collisions l N := by
  intro p hp
  obtain ⟨hm,he⟩ := mem_filter.mp hp
  refine mem_filter.mpr ⟨hm, ?_⟩
  rw [← Nat.sub_add_cancel h, iterate_add_apply, iterate_add_apply, he]

theorem energy_mono (N : ℕ) : Monotone fun k => energy k N := by
  intro k l h
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card (collisions_mono N h))) (sq_nonneg _)

theorem meetings_subset (k N : ℕ) : collisions k N ⊆ meetings N := by
  intro p hp
  obtain ⟨hm,he⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hm,k,he⟩

theorem energy_le_meetingRate (k N : ℕ) : energy k N ≤ meetingRate N :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card (meetings_subset k N))) (sq_nonneg _)

/-- The finite sample admits a common deadline, with no assumed bound on how
long an eventual meeting might take. -/
theorem stabilize (N : ℕ) : ∀ᶠ k : ℕ in atTop, collisions k N = meetings N := by
  have h : ∀ᶠ k : ℕ in atTop, ∀ p ∈ meetings N, p ∈ collisions k N := by
    refine (eventually_all_finset _).mpr fun p hp => ?_
    obtain ⟨hm,k,he⟩ := mem_filter.mp hp
    filter_upwards [eventually_ge_atTop k] with l hl
    exact collisions_mono N hl (mem_filter.mpr ⟨hm, he⟩)
  filter_upwards [h] with k hk
  exact Subset.antisymm (meetings_subset k N) (fun p hp => hk p hp)

theorem linear_late : Tendsto (cutoff 1 0 (fun N => 5*bits N)) atTop atTop := by
  apply threshold_atTop _ rate_lt_five
  refine tendsto_const_nhds.congr fun N => ?_
  simp only [Nat.cast_mul, Nat.cast_ofNat]
  exact (mul_div_cancel_right₀ _ (Nat.cast_pos.mpr (bits_pos N)).ne').symm

/-- The density of synchronous pairs that ever meet is exactly the
late collision coefficient. -/
theorem meeting_limit : Tendsto meetingRate atTop (𝓝 coefficient) := by
  have ex (N : ℕ) : ∃ k : ℕ, 5*bits N ≤ k ∧ collisions k N = meetings N :=
    ((eventually_ge_atTop _).and (stabilize N)).exists
  choose k h using ex
  have ht : Tendsto (cutoff 1 0 k) atTop atTop := by
    apply tendsto_atTop_mono _ linear_late
    intro N
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    exact sub_le_sub (Nat.cast_le.mpr (h N).1) le_rfl
  refine (late_energy_limit ht).congr fun N => ?_
  rw [energy, (h N).2, meetingRate]

theorem late_remainder {k : ℕ → ℕ} (hk : Tendsto (cutoff 1 0 k) atTop atTop) :
    Tendsto (fun N => meetingRate N - energy (k N) N) atTop (𝓝 0) := by
  simpa using meeting_limit.sub (late_energy_limit hk)

theorem meeting_iff : Tendsto meetingRate atTop (𝓝 (1/2)) ↔ Conjecture := by
  rw [← coefficient_iff]
  exact ⟨fun h => tendsto_nhds_unique meeting_limit h, fun h => h ▸ meeting_limit⟩

end Collatz.Phase
