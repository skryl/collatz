import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Weighted additive energy of a finite family
-/

namespace Collatz.Barrier

open Finset

/-- The weighted count of solutions to the additive energy equation. Distinct
indices need not give distinct values of the map. -/
noncomputable def energy (A : Finset ℕ) (f : ℕ → ℕ) (p : ℕ → ℝ) : ℝ :=
  ∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ A, ∑ w ∈ A,
    if f x + f w = f y + f z then p x * p y * p z * p w else 0

end Collatz.Barrier
