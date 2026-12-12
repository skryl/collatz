import Collatz.BarrierResidue

/-!
# The shorter slope test with variable block lengths
-/

namespace Collatz.Barrier.Strong.Y

open Finset Function
open scoped Classical

def Tall (k m G n : ℕ) : Prop :=
  ∀ i ≤ k+1000*m, 2^i ≤ 3^oddInputs i n * 2^(11*m/5+G)

def UniformRate : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ k m G lo : ℕ, 12100*m ≤ k → k < 12100*(m+1) → G ≤ 70*m →
    (((Ico lo (lo+2^k)).filter (Tall k m G)).card:ℝ) ≤ K * (2:ℝ)^k * 2^G * (965374/1000000:ℝ)^k

end Collatz.Barrier.Strong.Y
