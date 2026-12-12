import Collatz.FactorDef

/-!
# A finite test for a factorial quotient

The numerator indices are P and the denominator indices are A :: Q.
For each grid position i the first test bounds the excess valuation
of the numerator. The enlarged denominator A :: Q has the same
total as P. The second test checks a rational lower bound for the
growth of the quotient.
-/

namespace Collatz.Barrier.Strong.Factor

def floors : List ℕ → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | t :: ts, i, h => t*i/h + floors ts i h

def highFloors : List ℕ → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | t :: ts, i, h => (t*(i+1)-1)/h + highFloors ts i h

def rate : List ℕ → ℕ
  | [] => 1
  | t :: ts => t^t * rate ts

def test (H A : ℕ) (P Q : List ℕ) (i : ℕ) : Prop :=
  highFloors P i H ≤ floors Q i H +
    max (A*i/H) ((i-((H-2*A)*(i+1)-1)/H)/2)

instance (H A : ℕ) (P Q : List ℕ) (i : ℕ) : Decidable (test H A P Q i) := by
  unfold test
  infer_instance

def grid (H A : ℕ) (P Q : List ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => decide (test H A P Q n) && grid H A P Q n

theorem grid_test {H A n : ℕ} {P Q : List ℕ}
    (h : grid H A P Q n = true) : ∀ i < n, test H A P Q i := by
  induction n with
  | zero => exact fun _ h => by omega
  | succ n ih =>
    rw [grid, Bool.and_eq_true, decide_eq_true_eq] at h
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hl
    · exact h.1
    exact ih h.2 i hl

structure Certificate (H A D J S L : ℕ) (P Q : List ℕ) : Prop where
  hA : 0 < A
  hH : 2*A < H
  hD : 0 < D
  hp : ∀ t ∈ P, 0 < t ∧ t ≤ H
  hq : ∀ t ∈ Q, 0 < t ∧ t ≤ H
  sumP : P.sum = S
  sumQ : A + Q.sum = S
  size : H ≤ S
  count : Q.length + 2 = L
  check : grid H A P Q H = true
  growth : 2^J * (rate (A::Q))^D ≤ (rate P)^D

end Collatz.Barrier.Strong.Factor
