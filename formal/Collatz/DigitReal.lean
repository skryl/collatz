import Collatz.DigitWord
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp

/-!
# A square-root moment for reversed words

A fresh initial bit sends a value v to v/2 or (1+3v)/2.
The corresponding square roots have a strict average contraction
up to an absolute additive constant.
-/

namespace Collatz.Digit

open Finset

private noncomputable def cost (n w : ℕ) : ℝ :=
  Real.sqrt ((num n w : ℝ) / 2^n)

private theorem pair_bound (v : ℝ) (hv : 0 ≤ v) :
    Real.sqrt (v / 2) + Real.sqrt ((1 + 3*v) / 2) ≤ 1 + 39/20 * Real.sqrt v := by
  have he : Real.sqrt (v / 2) ≤ 29/40 * Real.sqrt v := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hv]
    linarith
  have ho : Real.sqrt ((1 + 3*v) / 2) ≤ 1 + 49/40 * Real.sqrt v := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [add_sq, mul_pow, Real.sq_sqrt hv]
    linarith [Real.sqrt_nonneg v]
  linarith

private theorem cost_step (n w : ℕ) :
    cost (1+n) (0+2^1*w) + cost (1+n) (1+2^1*w) ≤ 1 + 39/20 * cost n w := by
  unfold cost
  rw [num_append 1 n 0 w (by decide), num_append 1 n 1 w (by decide)]
  have he : num 1 0 = 0 := by decide
  have ho : num 1 1 = 1 := by decide
  have he' : ones 1 0 = 0 := by decide
  have ho' : ones 1 1 = 1 := by decide
  simp only [he, ho, he', ho', pow_zero, pow_one, mul_zero, mul_one, one_mul, zero_add,
    Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]
  rw [pow_add, pow_one, show (num n w : ℝ) / (2*2^n) = (num n w : ℝ)/2^n/2 by field_simp,
    show ((2:ℝ)^n + 3 * num n w) / (2*2^n) = (1 + 3*((num n w : ℝ) / 2^n)) / 2 by
      field_simp]
  exact pair_bound _ (by positivity)

private theorem cost_sum (n : ℕ) : ∑ w ∈ range (2^n), cost n w ≤ 20 * 2^n := by
  induction n with
  | zero => simp [cost, num]
  | succ n ih =>
    rw [Nat.add_comm n 1, sum_append 1 n, sum_comm]
    calc
      _ ≤ ∑ w ∈ range (2^n), (1 + 39/20 * cost n w) := by
        refine sum_le_sum fun w _ => ?_
        simpa only [pow_one, sum_range_succ, sum_range_zero, zero_add] using cost_step n w
      _ ≤ 20 * 2^(1+n) := by
        rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, Nat.cast_pow,
          Nat.cast_ofNat, pow_add, pow_one]
        linarith

/-- Uniform Markov bound for a large reversed numerator. -/
theorem num_tail (n L : ℕ) (hL : 0 < L) :
    ((((range (2^n)).filter fun w => L^2 * 2^n < num n w).card : ℝ) / 2^n) ≤
      20 / (L : ℝ) := by
  let s := (range (2^n)).filter fun w => L^2 * 2^n < num n w
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    (s.card : ℝ) * L = ∑ _w ∈ s, (L : ℝ) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ w ∈ s, cost n w := by
      refine sum_le_sum fun w hw => ?_
      have h := (mem_filter.mp hw).2
      unfold cost
      rw [← Real.sqrt_sq (Nat.cast_nonneg (α := ℝ) L)]
      apply Real.sqrt_le_sqrt
      apply (le_div_iff₀ (by positivity)).mpr
      exact_mod_cast h.le
    _ ≤ ∑ w ∈ range (2^n), cost n w :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun w _ _ => Real.sqrt_nonneg _)
    _ ≤ 20 * 2^n := cost_sum n

end Collatz.Digit
