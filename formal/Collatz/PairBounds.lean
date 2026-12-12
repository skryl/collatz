import Collatz.Pair
import Collatz.Fair

/-!
# Pair estimates used in the arithmetic and block applications
-/

namespace Collatz.Pair

/-- The basic survival estimate, with a constant uniform in state and time. -/
def TailBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 0 < n → ∀ s : State,
    Real.sqrt n * fair step n alive s ≤ C * (1 + s.1 + moment s)

/-- For equal initial counts it suffices to run linearly many steps in the
bit length of the initial offset to make the failure probability small. -/
def SmallOffsets : Prop :=
  ∀ d : ℕ, 0 < d → ∃ K : ℕ, 0 < K ∧ ∀ B : ℕ, 0 < B →
    ∀ c : ℤ, c.natAbs ≤ 2 ^ B → (d : ℝ) * fair step (K * B) alive (0, c) ≤ 1

end Collatz.Pair
