import Collatz.BarrierPade
import Mathlib.Tactic.Positivity

/-!
# Integer coefficient estimates for the Padé congruence

Two weighted binomial estimates suffice for the fixed ratio `N : r = 14 : 5`.
All comparisons here take place in the natural numbers.
-/

open Finset

namespace Collatz.Barrier.Pade

private theorem choose_weight {n i : ℕ} (h : i ≤ n) (a : ℕ) :
    n.choose i * a^i ≤ (a+1)^n := by
  rw [add_pow]
  have hm := single_le_sum (f := fun k => a^k * 1^(n-k) * (n.choose k : ℕ))
    (fun _ _ => Nat.zero_le _) (show i ∈ range (n+1) from mem_range.mpr (by omega))
  simpa [mul_comm] using hm

private theorem choose_two (n i : ℕ) : n.choose i ≤ 2^n := by
  by_cases h : i ≤ n
  · simpa using choose_weight h 1
  · simp [Nat.choose_eq_zero_of_lt (by omega : n < i)]

private theorem main_weight {i r : ℕ} (hi : i ≤ r) :
    (2*r-i).choose r * 8^(r-i) * 16^i ≤ 32^r := by
  calc
    _ ≤ 2^(2*r-i) * 8^(r-i) * 16^i :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (choose_two _ _))
    _ = _ := by
      rw [show (8:ℕ) = 2^3 by decide, show (16:ℕ) = 2^4 by decide,
        show (32:ℕ) = 2^5 by decide, ← pow_mul, ← pow_mul, ← pow_mul,
        ← pow_add, ← pow_add]
      congr 1
      omega

private theorem main_bound (N r : ℕ) :
    mainPart N r * 16^N ≤ 32^r * 17^N := by
  unfold mainPart
  rw [show (17 : ℕ) = 1+16 by decide, add_pow, Finset.sum_mul, Finset.mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hi' := mem_range.mp hi
  simp only [one_pow, one_mul, Nat.cast_id]
  split
  · next h =>
      calc
        _ = ((2*r-i).choose r * 8^(r-i) * 16^i) * 16^(N-i) * N.choose i := by
          conv_lhs => rhs; rw [show N = i + (N-i) by omega, pow_add]
          ring
        _ ≤ _ := by
          rw [← mul_assoc]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (main_weight h))
  · simp

private theorem rem_weight (i r : ℕ) :
    (i-r-1).choose r * (16^r * 15^r) ≤ 16^i := by
  by_cases hr : r ≤ i-r
  · calc
      _ ≤ (i-r).choose r * (16^r * 15^r) :=
           Nat.mul_le_mul_right _ (Nat.choose_le_choose _ (Nat.sub_le _ _))
      _ = ((i-r).choose r * 15^r) * 16^r := by ring
      _ ≤ (15+1)^(i-r) * 16^r := Nat.mul_le_mul_right _ (choose_weight hr _)
      _ = _ := by
        rw [show (15:ℕ)+1 = 16 by decide, ← pow_add, Nat.sub_add_cancel (by omega)]
  · simp [Nat.choose_eq_zero_of_lt (by omega : i-r-1 < r)]

private theorem rem_bound (N r : ℕ) :
    remainder N r * (16^r * 15^r) ≤ 24^N := by
  unfold remainder
  rw [show (24 : ℕ) = 16+8 by decide, add_pow, Finset.sum_mul]
  refine sum_le_sum fun i _ => ?_
  simp only [Nat.cast_id]
  split
  · simp
  · calc
      _ = ((i-r-1).choose r * (16^r * 15^r)) * 8^(N-i) * N.choose i := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (rem_weight _ _))

/-- The main coefficient is nonzero, by its term at index zero. -/
theorem main_pos (N r : ℕ) : 0 < mainPart N r := by
  refine sum_pos' (fun _ _ => Nat.zero_le _) ⟨0, by simp, ?_⟩
  simp only [Nat.zero_le, ite_true, Nat.choose_zero_right, one_mul, Nat.sub_zero]
  exact Nat.mul_pos (Nat.choose_pos (by omega)) (by positivity)

/-- The main coefficient saves at least `2ℓ` binary digits. -/
theorem main_small (l : ℕ) :
    2^(2*l) * mainPart (14*l) (5*l) ≤ 9^(9*l) := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 16^(14*l) by positivity)
  calc
    _ = 2^(2*l) * (mainPart (14*l) (5*l) * 16^(14*l)) := mul_assoc _ _ _
    _ ≤ 2^(2*l) * (32^(5*l) * 17^(14*l)) :=
      Nat.mul_le_mul_left _ (main_bound _ _)
    _ ≤ _ := by
      simp only [pow_mul, ← mul_pow]
      exact Nat.pow_le_pow_left (by decide) _

/-- The error coefficient saves at least `2ℓ` binary digits as well. -/
theorem rem_small (l : ℕ) :
    2^(2*l) * remainder (14*l) (5*l) ≤ 8^(9*l) := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 16^(5*l) * 15^(5*l) by positivity)
  calc
    _ = 2^(2*l) * (remainder (14*l) (5*l) * (16^(5*l) * 15^(5*l))) := mul_assoc _ _ _
    _ ≤ 2^(2*l) * 24^(14*l) := Nat.mul_le_mul_left _ (rem_bound _ _)
    _ ≤ _ := by
      simp only [pow_mul, ← mul_pow]
      exact Nat.pow_le_pow_left (by decide) _

end Collatz.Barrier.Pade
