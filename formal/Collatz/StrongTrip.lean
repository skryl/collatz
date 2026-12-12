import Collatz.StrongResidue
import Collatz.BarrierFourSharp
import Collatz.BarrierTrip

/-!
# Three full blocks with separate lists of possible differences
-/

namespace Collatz.Barrier.Strong

open Finset

noncomputable def tripleMass (a : ℝ) (P r₁ r₂ s₁ s₂ s₃ t₁ t₂ e B₁ B₂ j : ℕ) : ℝ :=
  ∑ x ∈ slab P t₁ B₁, ∑ y ∈ slab P t₂ B₂, ∑ z ∈ ending P e,
    if high P r₁ s₁ P x + high P r₂ s₂ P y + high P P s₃ P z = j then
      a^oddInputs P x * a^oddInputs P y * a^oddInputs P z else 0

private theorem pair_bound (a : ℝ) (ha : a = 1709000051/1000000000)
    (P r₁ r₂ s₁ s₂ t₁ t₂ B₁ B₂ D : ℕ)
    (h₁ : ∃ J₁ J₂ : Finset ℤ, J₁.card*J₂.card ≤ 2^D ∧
      ListOK J₁ P r₁ s₁ t₁ B₁ ∧ ListOK J₂ P r₂ s₂ t₂ B₂) :
    energy (slab P t₁ B₁) (high P r₁ s₁ P) (fun x => a^oddInputs P x) *
    energy (slab P t₂ B₂) (high P r₂ s₂ P) (fun x => a^oddInputs P x) ≤
      (2:ℝ)^(D+2) * ((5005/10000:ℝ) * (1+a)^4)^(2*P) := by
  have ha₀ : 0 ≤ a := by rw [ha]; positivity
  obtain ⟨J₁,J₂,hcard,hx,hy⟩ := h₁
  have hc : (J₁.card : ℝ) * J₂.card ≤ (2:ℝ)^D := by exact_mod_cast hcard
  have he (r s t B : ℕ) (J : Finset ℤ) (h : ListOK J P r s t B) :=
    energy_residues_of_bound a ha₀ P _ (four_bits_sharp a ha P)
      (slab P t B) (filter_subset _ _) (high P r s P) J h
  have hn : 0 ≤ energy (slab P t₂ B₂) (high P r₂ s₂ P) (fun x => a^oddInputs P x) := by
    unfold energy
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      sum_nonneg fun _ _ => by split_ifs <;> positivity
  apply (mul_le_mul (he _ _ _ _ _ hx) (he _ _ _ _ _ hy) hn (by positivity)).trans
  rw [pow_add, mul_assoc ((2:ℝ)^D)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (by positivity))
  rw [Nat.mul_comm 2 P, pow_mul]
  exact le_of_eq (by ring)

/-- The two list sizes are used only via a bound on their product. -/
theorem triple_bound (a : ℝ) (ha : a = 1709000051/1000000000)
    (P r₁ r₂ s₁ s₂ s₃ t₁ t₂ e B₁ B₂ D j : ℕ)
    (h₁ : ∃ J₁ J₂ : Finset ℤ, J₁.card*J₂.card ≤ 2^D ∧
      ListOK J₁ P r₁ s₁ t₁ B₁ ∧ ListOK J₂ P r₂ s₂ t₂ B₂) :
    (tripleMass a P r₁ r₂ s₁ s₂ s₃ t₁ t₂ e B₁ B₂ j)^4 ≤
      (2:ℝ)^(D+2) * (5005/10000:ℝ)^(2*P) * (1+a)^(4*(2*P)+2*P) * (a^e)^2 := by
  have ha₀ : 0 ≤ a := by rw [ha]; positivity
  have hp := pair_bound a ha P r₁ r₂ s₁ s₂ t₁ t₂ B₁ B₂ D h₁
  have hend := pow_le_pow_left₀ (sum_nonneg fun _ _ => sq_nonneg _)
    (ending_square P e a ha₀) 2
  unfold tripleMass
  apply (triple (slab P t₁ B₁) (slab P t₂ B₂) (ending P e)
    (high P r₁ s₁ P) (high P r₂ s₂ P) (high P P s₃ P)
    (fun x => a^oddInputs P x) (fun y => a^oddInputs P y) (fun z => a^oddInputs P z)
    (fun _ => pow_nonneg ha₀ _) (fun _ => pow_nonneg ha₀ _) (fun _ => pow_nonneg ha₀ _)
    (high_ending_inj P s₃ e) j).trans
  apply (mul_le_mul hp hend (sq_nonneg _) (by positivity)).trans_eq
  rw [mul_pow (5005/10000:ℝ), pow_add (1+a), pow_mul (1+a) 4,
    Nat.mul_comm 2 P, pow_mul (1+a) P 2]
  ring

end Collatz.Barrier.Strong
