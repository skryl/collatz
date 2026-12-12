import Collatz.BiasBlock
import Collatz.MeanHarmonic

/-!
# One signed parity and harmonic sums of time averages
-/

namespace Collatz.Harmonic

open Finset Filter Topology Collatz.Clock Collatz.Mean
open scoped Classical

/-- The parity at step m in the alphabet {-1,1}. -/
noncomputable def sign (m n : ℕ) : ℝ := 2 * (↑(shortcut^[m] n % 2):ℝ) - 1

/-- Average sign in the first m iterates, from time zero through m-1. -/
noncomputable def f (m n : ℕ) : ℝ := Bias.excess m n / m

/-- Harmonic weight on a half-open interval. -/
noncomputable def J (g : ℕ → ℝ) (A B : ℕ) : ℝ := ∑ n ∈ Ico A B, g n / n

noncomputable def L (g : ℕ → ℝ) (A : ℕ) : ℝ := J g A (2*A) - J g A (3*A)/2

/-- The discrepancy for the progression consisting of the last of every three. -/
noncomputable def error (m n : ℕ) : ℝ :=
  (if n%3 = 2 then 3 else 0) * f m n - f m n

noncomputable def bias (m : ℕ) : ℝ := (∑ n ∈ Icc 1 (2^m), sign m n / n) / m

theorem sign_bound (m n : ℕ) : |sign m n| ≤ 1 := by
  rcases Nat.mod_two_eq_zero_or_one (shortcut^[m] n) with h|h <;> norm_num [sign,h]

theorem f_bound (m n : ℕ) : |f m n| ≤ 1 := by
  by_cases hm : m = 0
  · simp [f,hm]
  rw [f,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)]
  exact (div_le_one (by positivity : (0:ℝ) < m)).mpr (Bias.mag m n)

end Collatz.Harmonic
