import Collatz.SharpPade

/-!
# Equal degrees in the Padé congruence

This specializes the general coefficient identity at `s = r`.
-/

open Finset PowerSeries

namespace Collatz.Barrier.Pade

/-- The positive sum coming from terms of degree at most `r` in `1-X`. -/
def mainPart (N r : ℕ) : ℕ :=
  ∑ i ∈ range (N + 1), if i ≤ r then
    N.choose i * (2*r-i).choose r * 8^(r-i) else 0

/-- The error term from the polynomial part, before applying its sign. -/
def remainder (N r : ℕ) : ℕ :=
  ∑ i ∈ range (N + 1), if i ≤ r then 0 else
    N.choose i * (i-r-1).choose r * 8^(N-i)

/-- A signed congruence with two positive binomial sums. -/
theorem identity (N r : ℕ) (hr : r ≤ N) :
    (9 : ℤ)^(N-r) ∣ 8^(N-r) * mainPart N r + (-1 : ℤ)^r * remainder N r := by
  simpa only [Strong.Pade.mainPart, Strong.Pade.remainder, mainPart, remainder, two_mul] using
    Strong.Pade.identity N r r hr

end Collatz.Barrier.Pade
