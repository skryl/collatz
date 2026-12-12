import Collatz.BarrierTripDef
import Collatz.BarrierFourEnergy
import Collatz.BarrierEnergy
import Collatz.TracePacking

/-!
# Three-block weighted concentration

The final block contributes the second moment of its fixed-count
weights. On each earlier block we use the residue list and the four-copy
estimate. The contribution maps need only be injective on the final block.
-/

namespace Collatz.Barrier

open Finset

/-- The full precision of the final block preserves its input residue. -/
theorem high_ending_inj (P s e : ℕ) : Set.InjOn (high P P s P) (ending P e : Set ℕ) := by
  intro x hx y hy hxy
  obtain ⟨hx₁,hx₂⟩ := mem_filter.mp hx
  obtain ⟨hy₁,hy₂⟩ := mem_filter.mp hy
  simp only [high, Nat.sub_self, pow_zero, Nat.div_one] at hxy
  have h₀ (z : ℕ) : 3^s * src P s (offset P z) + offset P z ≡ 0 [MOD 2^P] :=
    Nat.modEq_zero_iff_dvd.mpr (src_dvd P s _)
  have hx' := h₀ x
  rw [hxy] at hx'
  have hoff : offset P x ≡ offset P y [MOD 2^P] :=
    Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) (hx'.trans (h₀ y).symm)
  have h₁ (z : ℕ) (hz : oddInputs P z = e) : 3^e*z + offset P z ≡ 0 [MOD 2^P] := by
    rw [← hz, offset_eq]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  have hxy' := Nat.ModEq.add_right_cancel hoff ((h₁ x hx₂).trans (h₁ y hy₂).symm)
  exact (Nat.ModEq.cancel_left_of_coprime (coprime P e) hxy').eq_of_lt_of_lt
    (mem_range.mp hx₁) (mem_range.mp hy₁)

/-- At a fixed count the second moment is the first moment times the
common weight of an allowed word. -/
theorem ending_square (P e : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    (∑ z ∈ ending P e, (a ^ oddInputs P z) ^ 2) ≤ (1+a)^P * a^e := by
  have h : ∀ z ∈ ending P e, 0 ≤ z ∧ z < 0 + 2 ^ P := by
    intro z hz
    rw [zero_add]
    exact ⟨Nat.zero_le _, mem_range.mp (mem_filter.mp hz).1⟩
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (Trace.interval_parity_sum P 0 (ending P e) h a ha) (pow_nonneg ha e))
  rw [sum_mul]
  refine le_of_eq (sum_congr rfl fun z hz => ?_)
  rw [sq, (mem_filter.mp hz).2]

private theorem slab_nonneg (P r s u t : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    0 ≤ energy (slab P u t) (high P r s u) (fun x => a^oddInputs u x) := by
  unfold energy
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => by split_ifs <;> positivity

private theorem slab_bound (a : ℝ) (ha : 17/10 ≤ a) (ha' : a ≤ 171/100)
    (P r s u t : ℕ) (J : Finset ℤ) (h : ListOK J P r s u t) :
    energy (slab P u t) (high P r s u) (fun x => a^oddInputs u x) ≤
      (J.card:ℝ) * ((5024/10000:ℝ) * (1+a)^4)^u :=
  energy_residues a ha ha' u (slab P u t) (filter_subset _ _) (high P r s u) J h


/-- Point mass bound for the sum of three contributions. Only the
first of the two earlier blocks needs a nontrivial residue list. -/
theorem triple_bound (a : ℝ) (ha : 17/10 ≤ a) (ha' : a ≤ 171/100)
    (P r₁ r₂ s₁ s₂ s₃ u t₁ t₂ e j m : ℕ)
    (h₁ : ∃ J : Finset ℤ, J.card ≤ 2^(29*m) ∧ ListOK J P r₁ s₁ u t₁)
    (h₂ : ListOK {0} P r₂ s₂ u t₂) :
    (tripleMass a P r₁ r₂ s₁ s₂ s₃ u t₁ t₂ e j)^4 ≤
      (2:ℝ)^(29*m) * (5024/10000:ℝ)^(2*u) * (1+a)^(4*(2*u)+2*P) * (a^e)^2 := by
  have ha₀ : 0 ≤ a := by linarith
  obtain ⟨J,hJ,hlist⟩ := h₁
  have hj : (J.card : ℝ) ≤ (2:ℝ)^(29*m) := by exact_mod_cast hJ
  have hfirst := (slab_bound a ha ha' P r₁ s₁ u t₁ J hlist).trans
    (mul_le_mul_of_nonneg_right hj (by positivity))
  have hmid := slab_bound a ha ha' P r₂ s₂ u t₂ {0} h₂
  rw [card_singleton, Nat.cast_one, one_mul] at hmid
  have hpair := mul_le_mul hfirst hmid (slab_nonneg P r₂ s₂ u t₂ a ha₀) (by positivity)
  have hend := pow_le_pow_left₀ (sum_nonneg fun _ _ => sq_nonneg _)
    (ending_square P e a ha₀) 2
  unfold tripleMass
  apply (triple (slab P u t₁) (slab P u t₂) (ending P e)
    (high P r₁ s₁ u) (high P r₂ s₂ u) (high P P s₃ P)
    (fun x => a^oddInputs u x) (fun y => a^oddInputs u y) (fun z => a^oddInputs P z)
    (fun _ => pow_nonneg ha₀ _) (fun _ => pow_nonneg ha₀ _) (fun _ => pow_nonneg ha₀ _)
    (high_ending_inj P s₃ e) j).trans
  apply (mul_le_mul hpair hend (sq_nonneg _) (by positivity)).trans
  apply le_of_eq
  rw [show 2*u = u*2 by omega, show 2*P = P*2 by omega,
    pow_add (1+a) (4*(u*2)) (P*2), pow_mul (1+a) 4 (u*2),
    pow_mul (1+a) P 2, pow_mul ((1+a)^4) u 2,
    pow_mul (5024/10000:ℝ) u 2, mul_pow (5024/10000:ℝ) ((1+a)^4) u]
  ring

end Collatz.Barrier
