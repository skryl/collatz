import Collatz.BarrierSplit
import Collatz.BarrierEnergyDef

/-!
# Aggregating lists of signed numerator constraints

The initial block only needs the residue of its numerator difference
modulo a power of three. At the middle block each exact difference gives
both the binary and the ternary congruence of the split.
-/

namespace Collatz.Barrier.Strong

open Finset

private theorem sum_over_subset (A T : Finset ℕ) (hA : A ⊆ T)
    (f g : ℕ → ℝ) (hg : ∀ x, 0 ≤ g x) (h : ∀ x ∈ A, f x ≤ g x) :
    (∑ x ∈ A, f x) ≤ ∑ x ∈ T, g x :=
  (sum_le_sum h).trans (sum_le_sum_of_subset_of_nonneg hA fun x _ _ => hg x)

private theorem energy_of_constraints (a : ℝ) (ha₀ : 0 ≤ a) (P : ℕ)
    (A B : Finset ℕ) (hA : A ⊆ B) (g : ℕ → ℕ) (J : Finset ℤ)
    (Q : ℕ → ℕ → ℕ → ℕ → ℤ → Prop) [∀ x y z w j, Decidable (Q x y z w j)]
    (hj : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, ∀ w ∈ A,
      g x + g w = g y + g z → ∃ j ∈ J, Q x y z w j)
    {M : ℝ} (hM : ∀ j : ℤ, (∑ x ∈ B, ∑ y ∈ B, ∑ z ∈ B, ∑ w ∈ B,
      if Q x y z w j then
        a^oddInputs P x * a^oddInputs P y * a^oddInputs P z * a^oddInputs P w else 0) ≤ M) :
    energy A g (fun x => a^oddInputs P x) ≤ (J.card:ℝ) * M := by
  rw [← nsmul_eq_mul, ← sum_const]
  refine le_trans ?_ (sum_le_sum (s := J) (fun j _ => hM j))
  simp only [sum_comm (s := J) (t := B)]
  unfold energy
  refine sum_over_subset _ _ hA _ _ ?_ fun x hx =>
    sum_over_subset _ _ hA _ _ ?_ fun y hy =>
    sum_over_subset _ _ hA _ _ ?_ fun z hz =>
    sum_over_subset _ _ hA _ _ ?_ fun w hw => ?_
  · intro x
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      sum_nonneg fun _ _ => by split_ifs <;> positivity
  · intro y
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      sum_nonneg fun _ _ => by split_ifs <;> positivity
  · intro z
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> positivity
  · intro w
    exact sum_nonneg fun _ _ => by split_ifs <;> positivity
  · by_cases H : g x + g w = g y + g z
    · obtain ⟨j, hj₁, hj₂⟩ := hj x hx y hy z hz w hw H
      rw [ite_eq_left H]
      refine le_trans ?_ (single_le_sum (f := fun i => if Q x y z w i then
        a^oddInputs P x * a^oddInputs P y * a^oddInputs P z * a^oddInputs P w else 0)
        (fun _ _ => by split_ifs <;> positivity) hj₁)
      rw [ite_eq_left hj₂]
    · rw [ite_eq_right H]
      exact sum_nonneg fun _ _ => by split_ifs <;> positivity

/-- Use any finite list of exact signed numerator differences for a fixed cut. -/
theorem energy_of_offset_list (a : ℝ) (ha : a = 1709000051/1000000000)
    (P f u v : ℕ) (hu : u ≤ P)
    (A : Finset ℕ) (hA : A ⊆ range (2^P))
    (hf : ∀ x ∈ A, oddInputs P x = f)
    (hv : ∀ x ∈ A, oddInputs (P-u) (piece u (P-u) x) = v)
    (g : ℕ → ℕ) (J : Finset ℤ)
    (hj : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, ∀ w ∈ A, g x + g w = g y + g z →
      (offset P x:ℤ) - offset P y - offset P z + offset P w ∈ J)
    {M : ℝ}
    (hM : ∀ j : ℤ, (∑ x ∈ ending (P-u) v, ∑ y ∈ ending (P-u) v,
      ∑ z ∈ ending (P-u) v, ∑ w ∈ ending (P-u) v,
      if ((offset (P-u) x:ℤ) - offset (P-u) y - offset (P-u) z +
          offset (P-u) w - j) % (3:ℤ)^v = 0 then
        a^oddInputs (P-u) x * a^oddInputs (P-u) y *
          a^oddInputs (P-u) z * a^oddInputs (P-u) w else 0) ≤ M) :
    energy A g (fun x => a^oddInputs P x) ≤
      (J.card:ℝ) * (2 * ((5005/10000:ℝ) * (1+a)^4)^u * M) := by
  exact energy_of_constraints a (by rw [ha]; positivity) P A A (Subset.refl A) g J
    (fun x y z w j => (offset P x:ℤ) - offset P y - offset P z + offset P w = j)
    (fun x hx y hy z hz w hw h => ⟨_,hj x hx y hy z hz w hw h,rfl⟩)
    (fun j => split_energy a ha P f u v hu A hA hf hv j hM)

/-- For a list of possible trit residues apply the ternary bound directly. -/
theorem energy_of_trit_list (a : ℝ) (ha₀ : 0 ≤ a) (P f : ℕ)
    (A : Finset ℕ) (hA : A ⊆ ending P f) (g : ℕ → ℕ) (J : Finset ℤ)
    (hj : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, ∀ w ∈ A,
      g x + g w = g y + g z → ∃ j ∈ J,
      ((offset P x:ℤ) - offset P y - offset P z + offset P w - j) % (3:ℤ)^f = 0)
    {M : ℝ}
    (hM : ∀ j : ℤ, (∑ x ∈ ending P f, ∑ y ∈ ending P f,
      ∑ z ∈ ending P f, ∑ w ∈ ending P f,
      if ((offset P x:ℤ) - offset P y - offset P z +
          offset P w - j) % (3:ℤ)^f = 0 then
        a^oddInputs P x * a^oddInputs P y *
          a^oddInputs P z * a^oddInputs P w else 0) ≤ M) :
    energy A g (fun x => a^oddInputs P x) ≤ (J.card:ℝ) * M := by
  exact energy_of_constraints a ha₀ P A (ending P f) hA g J
    (fun x y z w j => ((offset P x:ℤ) - offset P y - offset P z + offset P w - j) %
      (3:ℤ)^f = 0) hj hM

end Collatz.Barrier.Strong
