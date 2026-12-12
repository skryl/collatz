import Collatz.Parity
import Mathlib.Analysis.Real.Sqrt

/-!
# Two paths driven by a common stream of fair binary digits

The lower count comes first. The other endpoint is 3^k times the first
plus c. The fresh bit records whether the first endpoint is odd.
-/

namespace Collatz.Pair

abbrev State := ℕ × ℤ

def step (s : State) (b : Bool) : State :=
  let k := s.1
  let c := s.2
  if c % 2 = 0 then
    (k, if b then (3 * c + 1 - (3 : ℤ)^k) / 2 else c / 2)
  else if b then
    if k = 0 then (1, (1 - 3 * c) / 2)
    else (k - 1, (c - (3 : ℤ)^(k - 1)) / 2)
  else (k + 1, (3 * c + 1) / 2)

noncomputable def alive (s : State) : ℝ := if s = (0, 0) then 0 else 1

noncomputable def z (s : State) : ℝ := (s.2 : ℝ) / (3 : ℝ)^s.1

noncomputable def moment (s : State) : ℝ := Real.sqrt |z s|

@[simp] theorem step_zero (b : Bool) : step (0, 0) b = (0, 0) := by
  cases b <;> norm_num [step]

end Collatz.Pair
