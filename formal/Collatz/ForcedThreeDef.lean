import Collatz.ForcedSaved

/-!
# A pair of inverse numerator bounds
The first bound is unconditional, the second applies when the last
summand in the reverse expansion is at most half of its maximum.
-/

namespace Collatz.Carry.Forced

/-- Upper bounds for twice the inverse error. A jump of two in the worst
cost prevents simultaneous full contributions from two adjacent terms. -/
noncomputable def pairEnvelope : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | n+1 =>
    let z := pairEnvelope n
    let b := 3*z.1 + 2^(worst (n+1)-1)
    (max b (3*(if worst (n+1) = worst n + 2 then z.2 else z.1) + 2^worst (n+1)), b)

theorem pairEnvelope_snd_le (n : ℕ) : (pairEnvelope n).2 ≤ (pairEnvelope n).1 := by
  cases n with
  | zero => exact le_rfl
  | succ n => rw [pairEnvelope]; exact le_max_left _ _

end Collatz.Carry.Forced
