import Collatz.BarrierResidue

/-!
# The translated homogeneous slope test
-/

namespace Collatz.Barrier.Strong

open Finset Function
open scoped Classical

/-- The slope stays above the prescribed level throughout the extended word. -/
def Tall (k m n : ℕ) : Prop :=
  ∀ i ≤ k+1000*m, 2^i ≤ 3^oddInputs i n * 2^(6*m/5)

/-- Uniform in the initial translate, including zero and periods crossing a dyadic boundary. -/
def UniformRate : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ k m lo : ℕ, 14000*m ≤ k → k < 14000*(m+1) →
    (((Ico lo (lo+2^k)).filter (Tall k m)).card:ℝ) ≤ K * (2:ℝ)^k * (9657251/10000000:ℝ)^k

end Collatz.Barrier.Strong
