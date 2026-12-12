import Collatz.Parity

/-!
# Joint regularity of two short disjoint segments
-/

namespace Collatz.Barrier.Strong

/-- The multiplicative growth on two disjoint segments in the first `k`
steps is at most `2^(78*m)`. Either segment may be empty. -/
def Regular (k m n : ℕ) : Prop :=
  ∀ i u j v : ℕ, i+u ≤ j → j+v ≤ k → u ≤ 1000*m → v ≤ 1000*m →
    3^(oddInputs u (shortcut^[i] n) + oddInputs v (shortcut^[j] n)) ≤ 2^(u+v+78*m)

end Collatz.Barrier.Strong
