import Collatz.BarrierPade
import Collatz.SharpPadeBounds

/-!
# Integer coefficient estimates for the Padé congruence

Two weighted binomial estimates suffice for the fixed ratio `N : r = 14 : 5`.
All comparisons here take place in the natural numbers.
-/

open Finset

namespace Collatz.Barrier.Pade

private theorem main_bound (N r : ℕ) : mainPart N r * 16^N ≤ 32^r * 17^N := by
  rw [show (32:ℕ) = 2^5 by decide, ← pow_mul]
  simpa only [Strong.Pade.mainPart, mainPart, two_mul, show r+4*r=5*r by omega] using
    Strong.Pade.main_bound N r r

private theorem rem_bound (N r : ℕ) :
    remainder N r * (16^r * 15^r) ≤ 24^N :=
  Strong.Pade.rem_bound N r r 15

/-- The main coefficient is nonzero, by its term at index zero. -/
theorem main_pos (N r : ℕ) : 0 < mainPart N r := by
  simpa only [Strong.Pade.mainPart, mainPart, two_mul] using Strong.Pade.main_pos N r r

/-- The main coefficient saves at least `2ℓ` binary digits. -/
theorem main_small (l : ℕ) :
    2^(2*l) * mainPart (14*l) (5*l) ≤ 9^(9*l) := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 16^(14*l) by positivity)
  calc
    _ = 2^(2*l) * (mainPart (14*l) (5*l) * 16^(14*l)) := mul_assoc _ _ _
    _ ≤ 2^(2*l) * (32^(5*l) * 17^(14*l)) :=
      Nat.mul_le_mul_left _ (main_bound _ _)
    _ ≤ _ := by
      simp only [pow_mul, ← mul_pow]
      exact Nat.pow_le_pow_left (by decide) _

/-- The error coefficient saves at least `2ℓ` binary digits as well. -/
theorem rem_small (l : ℕ) :
    2^(2*l) * remainder (14*l) (5*l) ≤ 8^(9*l) := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 16^(5*l) * 15^(5*l) by positivity)
  calc
    _ = 2^(2*l) * (remainder (14*l) (5*l) * (16^(5*l) * 15^(5*l))) := mul_assoc _ _ _
    _ ≤ 2^(2*l) * 24^(14*l) := Nat.mul_le_mul_left _ (rem_bound _ _)
    _ ≤ _ := by
      simp only [pow_mul, ← mul_pow]
      exact Nat.pow_le_pow_left (by decide) _

end Collatz.Barrier.Pade
