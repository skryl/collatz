import Collatz.BarrierResidue

/-!
# The translated slope test with a factorial quotient in the separation argument
-/

namespace Collatz.Barrier.Strong.Factor

open Finset Function
open scoped Classical

def Tall (k m G n : ℕ) : Prop :=
  ∀ i ≤ k+1000*m, 2^i ≤ 3^oddInputs i n * 2^(19*m/10+G)

def UniformRate : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ k m G lo : ℕ, 5030*m ≤ k → k < 5030*(m+1) → G ≤ 27*m →
    (((Ico lo (lo+2^k)).filter (Tall k m G)).card:ℝ) ≤ K * (2:ℝ)^k * 2^(G-G/4) * (964589/1000000:ℝ)^k

end Collatz.Barrier.Strong.Factor
