import Collatz.BarrierResidue

/-!
# The slope test with an adjustable total deficit
-/

namespace Collatz.Barrier.Strong.X

open Finset Function
open scoped Classical


def Tall (k m G n : ℕ) : Prop :=
  ∀ i ≤ k+1000*m, 2^i ≤ 3^oddInputs i n * 2^(11*m/5+G)

def UniformRate : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ k m G lo : ℕ, 14000*m ≤ k → k < 14000*(m+1) → G ≤ 70*m →
    (((Ico lo (lo+2^k)).filter (Tall k m G)).card:ℝ) ≤ K * (2:ℝ)^k * 2^G * (9655/10000:ℝ)^k

/-- The combined excess bound applies to any two short disjoint segments. -/
def Regular (k m n : ℕ) : Prop :=
  ∀ i u j v : ℕ, i+u ≤ j → j+v ≤ k → u ≤ 1000*m → v ≤ 1000*m →
    3^(oddInputs u (shortcut^[i] n) + oddInputs v (shortcut^[j] n)) ≤ 2^(u+v+116*m)

end Collatz.Barrier.Strong.X
