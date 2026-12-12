import Collatz.DigitBias
import Collatz.DigitWord
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Conditional discrepancies of consecutive parity blocks

For a split with a and b ones, the full numerator is the sum of the
left numerator multiplied by a power of two and the right numerator
multiplied by 3^a. Centered digit tests survive both transformations.
Averaging first on the right supplies a scale factor for the test on
the left. The masses of the counts are included in the discrepancies.
-/

namespace Collatz.Digit

open Finset

private theorem period_multiple {h : ℕ} (φ : Test h) (z k : ℕ) :
    φ.f (z + k * 3 ^ (h + 1)) = φ.f z := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul, ← Nat.add_assoc, φ.period, ih]

/-- Doubling the step interchanges the two nonzero digit offsets
modulo one full period. -/
private theorem center_binary {h : ℕ} (φ : Test h) (z n : ℕ) :
    φ.f z + φ.f (z + 2 ^ n * 3 ^ h) + φ.f (z + 2 * (2 ^ n * 3 ^ h)) = 0 := by
  induction n with
  | zero => simpa using φ.center z
  | succ n ih =>
    rw [pow_succ' (2 : ℕ), Nat.mul_assoc,
      show z + 2 * (2 * (2 ^ n * 3 ^ h)) =
        (z + 2 ^ n * 3 ^ h) + 2 ^ n * 3 ^ (h + 1) by rw [pow_succ]; ring,
      period_multiple, add_right_comm]
    exact ih

/-- Multiplication by 3^a shifts the tested digit by exactly a places. -/
private noncomputable def rightTest (a b j u : ℕ) (φ : Test (a+b+j)) : Test (b+j) where
  f v := φ.f (u + 3 ^ a * v)
  bound _ := φ.bound _
  period v := by
    rw [Nat.mul_add, ← pow_add, ← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc]
    exact φ.period _
  center v := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_left_comm (3 ^ a) 2, ← pow_add,
      ← Nat.add_assoc a b j, ← Nat.add_assoc u, ← Nat.add_assoc u]
    exact φ.center _

/-- The average over a fixed count is linear in the three terms
of the centering identity. -/
private theorem slice_center (n b : ℕ) (f g h : ℕ → ℝ) (hc : ∀ v, f v + g v + h v = 0) :
    slice n b f + slice n b g + slice n b h = 0 := by
  unfold slice
  rw [← add_div, ← add_div, ← sum_add_distrib, ← sum_add_distrib]
  rw [div_eq_mul_inv]
  apply mul_eq_zero_of_left
  apply sum_eq_zero
  intro x _
  by_cases hx : ones n x = b <;> simp [hx, hc]

/-- Split a uniform average according to the number of ones. -/
private theorem by_count (n : ℕ) (F : ℕ → ℕ → ℝ) :
    (∑ x ∈ range (2^n), F (ones n x) (num n x)) / 2^n =
      ∑ a ∈ range (n+1), slice n a (F a) := by
  simp only [slice, div_eq_mul_inv, ← sum_mul]
  rw [sum_comm (s := range (n+1))]
  congr 1
  apply sum_congr rfl
  intro x _
  rw [sum_eq_single_of_mem (ones n x)
    (mem_range.mpr (Nat.lt_succ_of_le (ones_le n x))) (by
      intro a _ ha
      rw [ite_eq_right (Ne.symm ha)]), ite_eq_left rfl]

private theorem slice_sum (m a n : ℕ) (F : ℕ → ℕ → ℝ) :
    slice m a (fun u => ∑ b ∈ range (n+1), F b u) =
      ∑ b ∈ range (n+1), slice m a (F b) := by
  simp only [slice, div_eq_mul_inv, ← sum_mul, ite_sum_zero]
  rw [sum_comm]

/-- Split the two uniform bit blocks, then expand each block by count.
The inner indicator enforces that the two counts add up to p. -/
theorem slice_append (m n p : ℕ) (f : ℕ → ℝ) :
    slice (m+n) p f =
      ∑ a ∈ range (m+1), ∑ b ∈ range (n+1), if a+b = p then
        slice m a (fun u => slice n b (fun v => f (2^n * u + 3^a * v))) else 0 := by
  let G := fun (a u b v : ℕ) => if a+b = p then f (2^n * u + 3^a * v) else 0
  let F := fun (a u : ℕ) => (∑ y ∈ range (2^n), G a u (ones n y) (num n y)) / 2^n
  have h : slice (m+n) p f = ∑ a ∈ range (m+1), slice m a (F a) := by
    rw [← by_count m F, slice, sum_append, pow_add (2 : ℝ)]
    simp only [F, div_eq_mul_inv, ← sum_mul]
    rw [mul_inv, mul_comm ((2 : ℝ) ^ m)⁻¹, ← mul_assoc]
    congr 2
    apply sum_congr rfl
    intro x hx
    apply sum_congr rfl
    intro y _
    rw [ones_append _ _ _ _ (mem_range.mp hx), num_append _ _ _ _ (mem_range.mp hx)]
  rw [h]
  apply sum_congr rfl
  intro a _
  have he : F a = fun u => ∑ b ∈ range (n+1), slice n b (G a u b) := by
    funext u
    exact by_count n (G a u)
  rw [he, slice_sum m a n (fun b u => slice n b (G a u b))]
  apply sum_congr rfl
  intro b _
  by_cases hab : a + b = p
  · simp only [G, ite_eq_left hab]
  · simp [G, hab, slice]

/-- At fixed counts the right average is a centered test on the left
whose absolute value is bounded by the discrepancy on the right. -/
private theorem averaged_test (n a b j : ℕ) (φ : Test (a+b+j)) :
    let F := fun u => slice n b (fun v => φ.f (2^n * u + 3^a * v))
    (∀ u, |F u| ≤ bias n b j) ∧
    (∀ u, F (u + 3^(a+(b+j)+1)) = F u) ∧
    (∀ u, F u + F (u + 3^(a+(b+j))) + F (u + 2*3^(a+(b+j))) = 0) := by
  refine ⟨fun u => slice_le n b j (rightTest a b j (2^n * u) φ), ?_, ?_⟩
  · intro u
    apply congrArg (slice n b)
    funext v
    rw [← Nat.add_assoc a b j, Nat.mul_add, Nat.add_right_comm (2 ^ n * u)]
    exact period_multiple φ _ _
  · intro u
    apply slice_center
    intro v
    rw [← Nat.add_assoc a b j, Nat.mul_add, Nat.mul_add, Nat.mul_left_comm (2^n) 2,
      Nat.add_right_comm (2 ^ n * u) (_ * 3 ^ _), Nat.add_right_comm (2 ^ n * u) (2 * _)]
    exact center_binary φ _ _

/-- Discrepancy is submultiplicative after summing over the possible
splits of the total count. The left digit is shifted by the count b
of the right block. -/
theorem bias_append (m n p j : ℕ) :
    bias (m+n) p j ≤ ∑ a ∈ range (m+1), ∑ b ∈ range (n+1),
      if a+b = p then bias m a (b+j) * bias n b j else 0 := by
  apply bias_le
  intro φ
  rw [slice_append]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro a _
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro b _
  by_cases h : a + b = p
  · subst p
    rw [ite_eq_left rfl, ite_eq_left rfl]
    obtain ⟨hb, hp, hc⟩ := averaged_test n a b j φ
    exact slice_scaled m a (b+j) _ hb hp hc
  · simp [h]

end Collatz.Digit
