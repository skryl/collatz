import Collatz.BarrierResidue

/-!
# The translated slope test with a symmetric binomial quotient in the separation argument
-/

namespace Collatz.Barrier.Strong.Sym

open Finset Function
open scoped Classical

def Tall (k m G n : ℕ) : Prop :=
  ∀ i ≤ k+1000*m, 2^i ≤ 3^oddInputs i n * 2^(11*m/5+G)

def UniformRate : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ k m G lo : ℕ, 6400*m ≤ k → k < 6400*(m+1) → G ≤ 27*m →
    (((Ico lo (lo+2^k)).filter (Tall k m G)).card:ℝ) ≤ K * (2:ℝ)^k * 2^(G-G/4) * (964898/1000000:ℝ)^k

end Collatz.Barrier.Strong.Sym
