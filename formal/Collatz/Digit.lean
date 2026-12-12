import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Reversed parity words and ternary digit tests

The least significant bit in a binary index occurs first in the
reversed word. Digits start at zero. All averages are finite.
-/

namespace Collatz.Digit

open Finset

/-- Number of ones in the low n bits. -/
def ones : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, w => w % 2 + ones n (w / 2)

/-- Integer numerator of the reversed word, with denominator 2^n. -/
def num : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, w => w % 2 * 2^n + 3^(w % 2) * num n (w / 2)

/-- A centered test of digit h, allowed to depend on every lower digit. -/
structure Test (h : ℕ) where
  f : ℕ → ℝ
  bound : ∀ z, |f z| ≤ 1
  period : ∀ z, f (z + 3^(h+1)) = f z
  center : ∀ z, f z + f (z + 3^h) + f (z + 2*3^h) = 0

instance (h : ℕ) : Inhabited (Test h) :=
  ⟨⟨fun _ => 0, by simp, by simp, by simp⟩⟩

/-- The probability mass assigned to count p. -/
noncomputable def mass (n p : ℕ) : ℝ :=
  (((range (2^n)).filter fun w => ones n w = p).card : ℝ) / 2^n

/-- Average the test at a prescribed count, with the original weights. -/
noncomputable def slice (n p : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ w ∈ range (2^n), if ones n w = p then f (num n w) else 0) / 2^n

/-- Worst discrepancy at digit p+j, with the mass of the count included. -/
noncomputable def bias (n p j : ℕ) : ℝ :=
  ⨆ φ : Test (p+j), |slice n p φ.f|

noncomputable def total (n j : ℕ) : ℝ := ∑ p ∈ range (n+1), bias n p j

theorem ones_le (n w : ℕ) : ones n w ≤ n := by
  induction n generalizing w with
  | zero => simp [ones]
  | succ n ih =>
    rw [ones]
    have := ih (w/2)
    omega

theorem mass_nonneg (n p : ℕ) : 0 ≤ mass n p := by
  unfold mass
  positivity

end Collatz.Digit
