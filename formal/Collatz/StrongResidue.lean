import Collatz.BarrierResidue

/-!
# Local residues with individual numerator bounds
-/

namespace Collatz.Barrier.Strong

open Finset Function
open scoped Classical

/-- Fix the count and an upper bound on the numerator. -/
def slab (P t B : ℕ) : Finset ℕ :=
  (range (2^P)).filter fun x => oddInputs P x = t ∧ offset P x ≤ B

/-- All signed differences of inputs to a balanced collision lie in a short list modulo the period. -/
def ListOK (J : Finset ℤ) (P r s t B : ℕ) : Prop :=
  ∀ x ∈ slab P t B, ∀ y ∈ slab P t B, ∀ z ∈ slab P t B, ∀ w ∈ slab P t B,
    high P r s P x + high P r s P w = high P r s P y + high P r s P z →
    ∃ j ∈ J, ((x:ℤ)-y-z+w-j) % 2^P = 0

end Collatz.Barrier.Strong
