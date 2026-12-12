import Collatz.Passage
import Collatz.DigitSample

/-!
# Decomposing a finite sample after a parity prefix

A final incomplete block costs at most its relative length. On the
complete blocks, fixing the low binary digits gives an exact average
over a progression of ternary stride. Its entry lies strictly below
that stride.
-/

namespace Collatz.Passage

open Finset

/-- Discarding the last `N - Q` terms of a bounded average. -/
theorem avg_truncate (N Q : ℕ) (f : ℕ → ℝ) (hf : ∀ n, f n ∈ Set.Icc (0:ℝ) 1)
    (h : Q ≤ N) : avg N f ≤ avg Q f + ((N-Q : ℕ):ℝ) / N := by
  have split : (∑ i ∈ range N, f i) =
      (∑ i ∈ range Q, f i) + ∑ j ∈ range (N-Q), f (Q+j) := by
    simpa only [Nat.add_sub_of_le h] using sum_range_add f Q (N-Q)
  rw [avg, split, add_div, avg]
  apply add_le_add
  · by_cases hz : Q = 0
    · simp [hz]
    exact div_le_div_of_nonneg_left (sum_nonneg fun i _ => (hf i).1)
      (by positivity) (by exact_mod_cast h)
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
    calc
      _ ≤ ∑ _j ∈ range (N-Q), (1:ℝ) := sum_le_sum fun j _ => (hf (Q+j)).2
      _ = ((N-Q : ℕ) : ℝ) := by simp

/-- On complete periods the shortcut lift gives the progression
average exactly, including when `M = 0`. -/
theorem avg_sample (k t M : ℕ) (f : ℕ → ℝ) :
    avg (2^k*(2^t*M)) (fun n => f (shortcut^[t+k] n)) =
      avg (2^k) (fun u => Digit.sample t (oddInputs k u) M (shortcut^[k] u) f) := by
  rw [avg, Digit.split_sum, avg]
  simp only [Function.iterate_add_apply, shortcut_lift, Digit.sample,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [mul_comm ((2:ℝ)^k), div_mul_eq_div_div, sum_div]

/-- First-period endpoints are already least nonnegative representatives. -/
theorem entry_lt (k u : ℕ) (hu : u < 2^k) : shortcut^[k] u < 3^oddInputs k u := by
  simpa only [mul_one] using Digit.entry_bound k 1 u (by simpa only [mul_one] using hu)

end Collatz.Passage
