import Collatz.Parity

/-!
# Regularity of short segments in a parity word
-/

namespace Collatz.Barrier

/-- Every segment of at most `973 * m` bits in the first `k` steps has
multiplicative growth at most `2 ^ (26 * m)` before additive corrections. -/
def Regular (k m n : ℕ) : Prop :=
  ∀ b v : ℕ, b + v ≤ k → v ≤ 973 * m →
    3 ^ oddInputs v (shortcut^[b] n) ≤ 2 ^ (v + 26 * m)

end Collatz.Barrier
