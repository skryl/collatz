import Collatz.BarrierEnergyDef
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod

/-!
# Weighted Cauchy–Schwarz for three summands

The first application of Cauchy–Schwarz separates the third summand from
the first two. The second counts equal sums of the first two by their
common difference, so it does not require either value map to be injective.
-/

namespace Collatz.Barrier

open Finset

variable {α β : Type}

/-- Total product weight of pairs having the same integer value. -/
private noncomputable def matching (S : Finset α) (T : Finset β)
    (f : α → ℤ) (g : β → ℤ) (p : α → ℝ) (q : β → ℝ) : ℝ :=
  ∑ x ∈ S, ∑ y ∈ T, if f x = g y then p x * q y else 0

/-- Group by the common value, allowing the ambient set of values to be enlarged. -/
private theorem matching_eq (S : Finset α) (T : Finset β)
    (f : α → ℤ) (g : β → ℤ) (p : α → ℝ) (q : β → ℝ)
    (V : Finset ℤ) (hV : ∀ x ∈ S, f x ∈ V) :
    matching S T f g p q =
      ∑ i ∈ V, (∑ x ∈ S, if f x = i then p x else 0) *
        ∑ y ∈ T, if g y = i then q y else 0 := by
  unfold matching
  simp only [sum_mul]
  rw [sum_comm (s := V)]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_eq_single_of_mem (f x) (hV x hx)]
  · rw [ite_eq_left rfl, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    by_cases h : f x = g y
    · simp [h]
    · simp [h, Ne.symm h]
  · intro i hi hne
    simp [Ne.symm hne]

private theorem matching_sq_le (S : Finset α) (T : Finset β)
    (f : α → ℤ) (g : β → ℤ) (p : α → ℝ) (q : β → ℝ) :
    matching S T f g p q ^ 2 ≤ matching S S f f p p * matching T T g g q q := by
  let V := S.image f ∪ T.image g
  have hf : ∀ x ∈ S, f x ∈ V := fun _ hx => mem_union_left _ (mem_image_of_mem _ hx)
  have hg : ∀ y ∈ T, g y ∈ V := fun _ hy => mem_union_right _ (mem_image_of_mem _ hy)
  rw [matching_eq S T f g p q V hf, matching_eq S S f f p p V hf,
    matching_eq T T g g q q V hg]
  simpa only [sq] using sum_mul_sq_le_sq_mul_sq V
    (fun i => ∑ x ∈ S, if f x = i then p x else 0)
    (fun i => ∑ y ∈ T, if g y = i then q y else 0)

private theorem matching_inj (S : Finset α) (f : α → ℤ) (p : α → ℝ)
    (hi : Set.InjOn f (S : Set α)) :
    matching S S f f p p = ∑ x ∈ S, p x ^ 2 := by
  unfold matching
  refine sum_congr rfl fun x hx => ?_
  rw [sum_eq_single_of_mem x hx]
  · simp [sq]
  · intro y hy hne
    exact ite_eq_right fun h => hne (hi hy hx h.symm)

private def diff (f : ℕ → ℕ) (x : ℕ × ℕ) : ℤ := (f x.1 : ℤ) - f x.2

private noncomputable def wt (p q : ℕ → ℝ) (x : ℕ × ℕ) : ℝ := p x.1 * q x.2

private theorem matching_diff (A : Finset ℕ) (f : ℕ → ℕ) (p : ℕ → ℝ) :
    matching (A ×ˢ A) (A ×ˢ A) (diff f) (diff f) (wt p p) (wt p p) = energy A f p := by
  simp only [matching, energy, sum_product, diff, wt, ← mul_assoc]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ =>
    sum_congr rfl fun z _ => sum_congr rfl fun w _ => ?_
  simp only [show ((f x : ℤ) - f y = (f z : ℤ) - f w) ↔ f x + f w = f y + f z by omega]

private theorem matching_neg (S : Finset α) (f : α → ℤ) (p : α → ℝ) :
    matching S S (fun x => -f x) (fun x => -f x) p p = matching S S f f p p := by
  simp [matching]

private def pairSum (f g : ℕ → ℕ) (x : ℕ × ℕ) : ℤ := (f x.1 : ℤ) + g x.2

private theorem matching_pair (A B : Finset ℕ) (f g : ℕ → ℕ) (p q : ℕ → ℝ) :
    matching (A ×ˢ B) (A ×ˢ B) (pairSum f g) (pairSum f g) (wt p q) (wt p q) =
    matching (A ×ˢ A) (B ×ˢ B) (diff f) (fun x => -diff g x) (wt p p) (wt q q) := by
  simp only [matching, sum_product, pairSum, diff, wt]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm (s := B)]
  refine sum_congr rfl fun z _ => sum_congr rfl fun y _ => sum_congr rfl fun w _ => ?_
  simp only [show ((f x : ℤ) + g y = (f z : ℤ) + g w) ↔
    (f x : ℤ) - f z = -((g y : ℤ) - g w) by omega]
  congr 1
  ac_rfl

/-- Cauchy–Schwarz for the mass at one value of a threefold sum. The third
value map is injective on its support, while the first two contribute their
full additive energies. -/
theorem triple (A B C : Finset ℕ) (f g h : ℕ → ℕ) (p q r : ℕ → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) (hr : ∀ x, 0 ≤ r x)
    (hi : Set.InjOn h (C : Set ℕ)) (j : ℕ) :
    (∑ x ∈ A, ∑ y ∈ B, ∑ z ∈ C,
      if f x + g y + h z = j then p x * q y * r z else 0) ^ 4 ≤
      energy A f p * energy B g q * (∑ z ∈ C, r z ^ 2) ^ 2 := by
  let k : ℕ → ℤ := fun z => (j : ℤ) - h z
  have hk : Set.InjOn k (C : Set ℕ) := by
    intro x hx y hy hxy
    apply hi hx hy
    dsimp [k] at hxy
    omega
  have he : (∑ x ∈ A, ∑ y ∈ B, ∑ z ∈ C,
      if f x + g y + h z = j then p x * q y * r z else 0) =
      matching (A ×ˢ B) C (pairSum f g) k (wt p q) r := by
    simp only [matching, sum_product, pairSum, k, wt]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
    simp only [show f x + g y + h z = j ↔ (f x : ℤ) + g y = (j : ℤ) - h z by omega]
    rfl
  have h₀ : 0 ≤ matching (A ×ˢ B) C (pairSum f g) k (wt p q) r := by
    rw [← he]
    refine sum_nonneg fun x _ => sum_nonneg fun y _ => sum_nonneg fun z _ => ?_
    split
    · exact mul_nonneg (mul_nonneg (hp x) (hq y)) (hr z)
    · exact le_rfl
  have h₁ := matching_sq_le (A ×ˢ B) C (pairSum f g) k (wt p q) r
  rw [matching_inj C k r hk, matching_pair] at h₁
  have h₂ := matching_sq_le (A ×ˢ A) (B ×ˢ B)
    (diff f) (fun x => -diff g x) (wt p p) (wt q q)
  rw [matching_neg, matching_diff, matching_diff] at h₂
  rw [he, show 4 = 2 * 2 by decide, pow_mul]
  refine (pow_le_pow_left₀ (pow_nonneg h₀ 2) h₁ 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)

end Collatz.Barrier
