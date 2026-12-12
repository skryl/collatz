import Collatz.BarrierEnergyDef
import Collatz.BarrierFour

/-!
# Pulling a short list of residues back to additive energy
-/

namespace Collatz.Barrier

open Finset

private theorem sum_over_subset (A T : Finset ℕ) (hA : A ⊆ T)
    (f g : ℕ → ℝ) (hg : ∀ x, 0 ≤ g x) (h : ∀ x ∈ A, f x ≤ g x) :
    (∑ x ∈ A, f x) ≤ ∑ x ∈ T, g x :=
  (sum_le_sum h).trans (sum_le_sum_of_subset_of_nonneg hA fun x _ _ => hg x)

/-- An additive collision of block values can force any short list of
residues of the signed sum of the corresponding input words. -/
theorem energy_residues_of_bound (a : ℝ) (ha₀ : 0 ≤ a) (u : ℕ) (M : ℝ)
    (hb : ∀ j : ℤ, (∑ x ∈ range (2^u), ∑ y ∈ range (2^u), ∑ z ∈ range (2^u), ∑ w ∈ range (2^u),
      if ((x:ℤ) - y - z + w - j) % (2^u) = 0 then
        a^oddInputs u x * a^oddInputs u y * a^oddInputs u z * a^oddInputs u w else 0) ≤ M)
    (A : Finset ℕ) (hA : A ⊆ range (2^u)) (f : ℕ → ℕ) (J : Finset ℤ)
    (hj : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, ∀ w ∈ A,
      f x + f w = f y + f z → ∃ j ∈ J, ((x:ℤ)-y-z+w-j) % 2^u = 0) :
    energy A f (fun x => a^oddInputs u x) ≤
      (J.card:ℝ) * M := by
  rw [← nsmul_eq_mul, ← sum_const]
  refine le_trans ?_ (sum_le_sum (s := J) (fun j _ => hb j))
  simp only [sum_comm (s := J) (t := range (2^u))]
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
  · by_cases H : f x + f w = f y + f z
    · obtain ⟨j, hj₁, hj₂⟩ := hj x hx y hy z hz w hw H
      rw [ite_eq_left H]
      refine le_trans ?_ (single_le_sum (f := fun i => if ((x:ℤ)-y-z+w-i) % 2^u = 0 then
        a^oddInputs u x * a^oddInputs u y * a^oddInputs u z * a^oddInputs u w else 0)
        (fun _ _ => by split_ifs <;> positivity) hj₁)
      rw [ite_eq_left hj₂]
    · rw [ite_eq_right H]
      exact sum_nonneg fun _ _ => by split_ifs <;> positivity

/-- An additive collision of block values can force any short list of
residues of the signed sum of the corresponding input words. -/
theorem energy_residues (a : ℝ) (ha : 17/10 ≤ a) (ha' : a ≤ 171/100) (u : ℕ)
    (A : Finset ℕ) (hA : A ⊆ range (2^u)) (f : ℕ → ℕ) (J : Finset ℤ)
    (hj : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, ∀ w ∈ A,
      f x + f w = f y + f z → ∃ j ∈ J, ((x:ℤ)-y-z+w-j) % 2^u = 0) :
    energy A f (fun x => a^oddInputs u x) ≤
      (J.card:ℝ) * ((5024/10000:ℝ) * (1+a)^4)^u :=
  energy_residues_of_bound a (by linarith) u _ (four_bits a ha ha' u) A hA f J hj

end Collatz.Barrier
