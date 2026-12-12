import Collatz.BarrierResidue

/-!
# The shorter slope test with variable block lengths
-/

namespace Collatz.Barrier.Strong.Y

open Finset Function
open scoped Classical

def TallAt (k m W G n : ℕ) : Prop :=
  ∀ i ≤ k+1000*m, 2^i ≤ 3^oddInputs i n * 2^(W+G)

def Tall (k m G n : ℕ) : Prop := TallAt k m (11*m/5) G n

theorem TallAt.tall {k m W G n : ℕ} (h : TallAt k m W G n) (hw : W ≤ 11*m/5) :
    Tall k m G n := fun i hi =>
  (h i hi).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))

def UniformRate : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ k m G lo : ℕ, 12100*m ≤ k → k < 12100*(m+1) → G ≤ 70*m →
    (((Ico lo (lo+2^k)).filter (Tall k m G)).card:ℝ) ≤ K * (2:ℝ)^k * 2^G * (965374/1000000:ℝ)^k

end Collatz.Barrier.Strong.Y
