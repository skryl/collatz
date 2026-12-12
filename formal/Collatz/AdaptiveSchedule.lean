import Collatz.Descent

/-!
# A rank schedule which slows down near the target

Above the target R, a stage starts at rank q and costs at most q steps.
The gap q-R decreases by a tenth or more. When eight times that gap
fits in R, reserve 128 stages. The last crossing can then be made in
one stage with a very small fractional rank loss.
-/

namespace Collatz.Adaptive

open Finset Collatz.Descent
open scoped Classical

/-- The next rank truncates the geometric schedule very near the target. -/
def nextRank (R q : ℕ) : ℕ :=
  if 5000000 * (q-R) ≤ R then R else R + 9 * (q-R) / 10

theorem rank_bounds {R q : ℕ} (hq : R < q) :
    R ≤ nextRank R q ∧ nextRank R q < q ∧ 9*q ≤ 10*nextRank R q + 9 ∧
      q ≤ nextRank R q + 1 + R/5000000 + (q-R)/10 := by
  unfold nextRank
  split <;> omega

/-- The small-rank part of the budget with i stages left. -/
def Reserve (R r q t i : ℕ) : Prop :=
  0 < i ∧ i ≤ 128 ∧ t + i*R + 10*(q-R) ≤ 128*r ∧
    8 * 10^(128-i) * (q-R) ≤ 9^(128-i) * R

/-- Either the rank alone still pays for the rest, or we have entered
the final geometric part with a bounded number of stages. -/
def Ready (R r q t : ℕ) : Prop :=
  t + 128*q ≤ 128*r ∨ ∃ i, Reserve R r q t i

theorem initial (R r : ℕ) : Ready R r r 0 :=
  Or.inl (by omega)

theorem budget {R r q t : ℕ} (hq : R < q) (h : Ready R r q t) :
    t + q ≤ 128*r := by
  rcases h with h | ⟨i, hi, _, ht, _⟩
  · omega
  have : R ≤ i*R := Nat.le_mul_of_pos_left _ hi
  omega

private theorem reserve_step {R r q t i : ℕ} (h : Reserve R r q t i)
    (hp : R < nextRank R q) {j : ℕ} (hj : j ≤ q) :
    Reserve R r (nextRank R q) (t+j) (i-1) := by
  obtain ⟨hi, hi', ht, hz⟩ := h
  have hn : R < 5000000 * (q-R) := by
    unfold nextRank at hp
    split at hp <;> omega
  have htwo : 1 < i := by
    by_contra! hle
    have he : i = 1 := by omega
    subst i
    norm_num at hz
    omega
  have hd : 10*(nextRank R q - R) ≤ 9*(q-R) := by
    unfold nextRank
    split <;> omega
  refine ⟨by omega, by omega, ?_, ?_⟩
  · rw [Nat.sub_mul, one_mul]
    have : R ≤ i*R := Nat.le_mul_of_pos_left _ hi
    omega
  · rw [show 128 - (i-1) = 128-i+1 by omega, pow_succ, pow_succ]
    calc
      _ = (8 * 10^(128-i)) * (10*(nextRank R q - R)) := by ring
      _ ≤ (8 * 10^(128-i)) * (9*(q-R)) := Nat.mul_le_mul_left _ hd
      _ = 9 * (8 * 10^(128-i) * (q-R)) := by ring
      _ ≤ 9 * (9^(128-i) * R) := Nat.mul_le_mul_left 9 hz
      _ = _ := by ring

theorem advance {R r q t : ℕ} (hq : R < q) (h : Ready R r q t)
    (hp : R < nextRank R q) {j : ℕ} (hj : j ≤ q) :
    Ready R r (nextRank R q) (t+j) := by
  rcases h with ht | ⟨i, hi⟩
  · by_cases hz : 8*(q-R) ≤ R
    · have hi : Reserve R r q t 128 := by
        refine ⟨by decide, le_rfl, by omega, ?_⟩
        simpa using hz
      exact Or.inr ⟨_, reserve_step hi hp hj⟩
    · left
      unfold nextRank
      split <;> omega
  exact Or.inr ⟨_, reserve_step hi hp hj⟩

end Collatz.Adaptive
