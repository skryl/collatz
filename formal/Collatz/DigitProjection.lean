import Collatz.DigitMix

/-!
# Projecting the digit estimate onto arbitrary periodic tests

Group the words by their number of ones. At each count the same
translation acts on every numerator, so the slice estimate applies
before summing over counts.
-/

namespace Collatz.Digit

open Finset

/-- Average a test of the count and the numerator translated by the
input b times the ternary multiplier of the word. -/
noncomputable def projection (t b : ℕ) (H : ℕ → ℕ → ℝ) : ℝ :=
  (∑ w ∈ range (2^t), H (ones t w) (num t w + 3^(ones t w)*b)) / 2^t

theorem projection_eq_sum (t b : ℕ) (H : ℕ → ℕ → ℝ) :
    projection t b H =
      ∑ p ∈ range (t+1), slice t p (fun z => H p (z+3^p*b)) := by
  unfold projection slice
  rw [← sum_div, sum_comm]
  congr 1
  apply sum_congr rfl
  intro w _
  rw [sum_ite_eq, ite_eq_left (mem_range.mpr (Nat.lt_succ_of_le (ones_le t w)))]

/-- The difference from a complete average over the translated input
is bounded by the total discrepancies of the first g offsets. -/
theorem projection_mix (t g b : ℕ) (H : ℕ → ℕ → ℝ)
    (hr : ∀ p z, H p z ∈ Set.Icc (0:ℝ) 1)
    (hp : ∀ p z, H p (z+3^(p+g)) = H p z) :
    |projection t b H - (∑ c ∈ range (3^g), projection t c H) / 3^g| ≤
      ∑ j ∈ range g, total t j := by
  simp only [projection_eq_sum, total]
  rw [sum_comm (s := range (3^g)), sum_div, ← sum_sub_distrib, sum_comm (s := range g)]
  exact (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun p _ => slice_mix t p g b (H p) (hr p) (hp p))

end Collatz.Digit
