import Collatz.BarrierResidue

/-!
# Joint mass at a fixed sum of three block contributions
-/

namespace Collatz.Barrier

open Finset

/-- Restricting the first two blocks to controlled slabs and the last
one to a prescribed count, record the total weight at the sum j. -/
noncomputable def tripleMass (a : ℝ) (P r₁ r₂ s₁ s₂ s₃ u t₁ t₂ e j : ℕ) : ℝ :=
  ∑ x ∈ slab P u t₁, ∑ y ∈ slab P u t₂, ∑ z ∈ ending P e,
    if high P r₁ s₁ u x + high P r₂ s₂ u y + high P P s₃ P z = j then
      a^oddInputs u x * a^oddInputs u y * a^oddInputs P z else 0

end Collatz.Barrier
