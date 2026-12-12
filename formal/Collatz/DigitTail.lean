import Collatz.DigitReal

/-!
# Truncating a family of digit tests

Each reversed word contributes to only one count slice. Summing over
an arbitrary set of counts therefore incurs the numerator tail bound
once per tested digit, independently of the size of that set.
-/

namespace Collatz.Digit

open Finset

private theorem removed_digit_le (n j L : ℕ) (T : Finset ℕ) (hL : 0 < L)
    (φ : ∀ p : ℕ, Test (p+j)) :
    (∑ p ∈ T, slice n p (fun z => if z ≤ L^2 * 2^n then 0 else (φ p).f z)) ≤
      20 / (L : ℝ) := by
  unfold slice
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [← div_eq_mul_inv, sum_comm, ← div_eq_mul_inv]
  refine le_trans ?_ (num_tail n L hL)
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← sum_boole]
  refine sum_le_sum fun w _ => ?_
  rw [sum_ite_eq]
  by_cases h : L^2 * 2^n < num n w
  · rw [ite_eq_left h, ite_eq_right (not_le.mpr h)]
    split
    · exact le_trans (le_abs_self _) ((φ _).bound _)
    · exact zero_le_one
  · simp [h, Nat.le_of_not_gt h]

/-- Restricting all count slices to large numerators costs at most
the number of tests times the uniform Markov bound. -/
theorem sum_removed_le (n k L : ℕ) (T : Finset ℕ) (hL : 0 < L)
    (φ : ∀ p j : ℕ, Test (p+j)) :
    (∑ p ∈ T, ∑ j ∈ range k,
      slice n p (fun z => if z ≤ L^2 * 2^n then 0 else (φ p j).f z)) ≤
      20 * (k : ℝ) / L := by
  rw [sum_comm]
  calc
    _ ≤ ∑ _j ∈ range k, 20 / (L : ℝ) :=
      sum_le_sum fun j _ => removed_digit_le n j L T hL (fun p => φ p j)
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, ← mul_div_assoc, mul_comm]

end Collatz.Digit
