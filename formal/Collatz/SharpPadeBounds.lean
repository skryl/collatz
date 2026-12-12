import Collatz.SharpPade
import Mathlib.Tactic.Positivity

/-!
# Integer coefficient estimates for the Padé congruence

Two weighted binomial estimates suffice for the fixed ratio `N : r : s = 57 : 21 : 19`.
All comparisons here take place in the natural numbers.
-/

open Finset

namespace Collatz.Barrier.Strong.Pade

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

private theorem main_weight {i r s : ℕ} (hi : i ≤ s) :
    (r+s-i).choose r * 8^(s-i) * 16^i ≤ 2^(r+4*s) := by
  calc
    _ ≤ 2^(r+s-i) * 8^(s-i) * 16^i :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (choose_two _ _))
    _ = _ := by
      rw [show (8:ℕ) = 2^3 by decide, show (16:ℕ) = 2^4 by decide,
         ← pow_mul, ← pow_mul,
        ← pow_add, ← pow_add]
      congr 1
      omega

/-- Bound the main part by a single binomial sum. -/
theorem main_bound (N r s : ℕ) :
    mainPart N r s * 16^N ≤ 2^(r+4*s) * 17^N := by
  unfold mainPart
  rw [show (17 : ℕ) = 1+16 by decide, add_pow, Finset.sum_mul, Finset.mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hi' := mem_range.mp hi
  simp only [one_pow, one_mul, Nat.cast_id]
  split
  · next h =>
      calc
        _ = ((r+s-i).choose r * 8^(s-i) * 16^i) * 16^(N-i) * N.choose i := by
          conv_lhs => rhs; rw [show N = i + (N-i) by omega, pow_add]
          ring
        _ ≤ _ := by
          rw [← mul_assoc]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (main_weight h))
  · simp

private theorem rem_weight (i r s a : ℕ) (hsi : s ≤ i) :
    (i-s-1).choose r * ((a+1)^s * a^r) ≤ (a+1)^i := by
  by_cases hr : r ≤ i-s
  · calc
      _ ≤ (i-s).choose r * ((a+1)^s * a^r) :=
           Nat.mul_le_mul_right _ (Nat.choose_le_choose _ (Nat.sub_le _ _))
      _ = ((i-s).choose r * a^r) * (a+1)^s := by ring
      _ ≤ (a+1)^(i-s) * (a+1)^s := Nat.mul_le_mul_right _ (choose_weight hr _)
      _ = _ := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
  · simp [Nat.choose_eq_zero_of_lt (by omega : i-s-1 < r)]

/-- Bound the polynomial part with binomial weight `a`. -/
theorem rem_bound (N r s a : ℕ) :
    remainder N r s * ((a+1)^s * a^r) ≤ (a+1+8)^N := by
  unfold remainder
  rw [add_pow (a+1) 8 N, Finset.sum_mul]
  refine sum_le_sum fun i _ => ?_
  simp only [Nat.cast_id]
  split
  · simp
  · calc
      _ = ((i-s-1).choose r * ((a+1)^s * a^r)) * 8^(N-i) * N.choose i := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (rem_weight _ _ _ _ (by omega)))

/-- The main coefficient is nonzero, by its term at index zero. -/
theorem main_pos (N r s : ℕ) : 0 < mainPart N r s := by
  refine sum_pos' (fun _ _ => Nat.zero_le _) ⟨0, by simp, ?_⟩
  simp only [Nat.zero_le, ite_true, Nat.choose_zero_right, one_mul, Nat.sub_zero]
  exact Nat.mul_pos (Nat.choose_pos (by omega)) (by positivity)

/-- The main coefficient saves at least `11ℓ` binary digits. -/
theorem main_small (l : ℕ) :
    2^(11*l) * mainPart (57*l) (21*l) (19*l) ≤ 9^(36*l) := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 16^(57*l) by positivity)
  calc
    _ = 2^(11*l) * (mainPart (57*l) (21*l) (19*l) * 16^(57*l)) := mul_assoc _ _ _
    _ ≤ 2^(11*l) * (2^(97*l) * 17^(57*l)) :=
      Nat.mul_le_mul_left _ (show mainPart (57*l) (21*l) (19*l)*16^(57*l) ≤ 2^(97*l)*17^(57*l) by
        simpa [show 21*l+4*(19*l) = 97*l by ring] using main_bound (57*l) (21*l) (19*l))
    _ ≤ _ := by
      simp only [pow_mul, ← mul_pow]
      exact Nat.pow_le_pow_left (by decide) _

/-- The error coefficient saves at least `11ℓ` binary digits as well. -/
theorem rem_small (l : ℕ) :
    2^(11*l) * remainder (57*l) (21*l) (19*l) ≤ 8^(38*l) := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 21^(19*l) * 20^(21*l) by positivity)
  calc
    _ = 2^(11*l) * (remainder (57*l) (21*l) (19*l) * (21^(19*l) * 20^(21*l))) := mul_assoc _ _ _
    _ ≤ 2^(11*l) * 29^(57*l) := Nat.mul_le_mul_left _ (rem_bound _ _ _ 20)
    _ ≤ _ := by
      simp only [pow_mul, ← mul_pow]
      exact Nat.pow_le_pow_left (by decide) _

end Collatz.Barrier.Strong.Pade
