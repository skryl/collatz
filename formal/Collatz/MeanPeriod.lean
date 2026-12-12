import Collatz.Mean
import Collatz.DigitTransfer

/-!
# The mean recurrence on complete binary periods

One shortcut step splits a half-open interval into an ordinary
interval and the progression 2 modulo 3. On the latter we apply
the digit transfer after t further steps. Only a short initial
segment of either average can see a change of label.
-/

namespace Collatz.Mean

open Finset Collatz.Passage

/-- Functions with values in the unit interval that agree from P
onward have averages differing by at most P/N. -/
private theorem initial_error (P N : ℕ) (u v : ℕ → ℝ)
    (hu : ∀ n, u n ∈ Set.Icc (0:ℝ) 1) (hv : ∀ n, v n ∈ Set.Icc (0:ℝ) 1)
    (he : ∀ n, P ≤ n → u n = v n) :
    |avg N u - avg N v| ≤ (P:ℝ) / N := by
  rw [avg, avg, ← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N),
    ← sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ n ∈ range N, if n < P then (1:ℝ) else 0 := by
      apply sum_le_sum
      intro n _
      by_cases h : n < P
      · rw [ite_eq_left h, abs_sub_le_iff]
        constructor <;> linarith only [(hu n).1, (hu n).2, (hv n).1, (hv n).2]
      · rw [ite_eq_right h, he n (le_of_not_gt h), sub_self, abs_zero]
    _ ≤ (P:ℝ) := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      have hs : (range N).filter (fun n => n < P) ⊆ range P :=
        fun _ hn => mem_range.mpr (mem_filter.mp hn).2
      exact_mod_cast (card_le_card hs).trans_eq (card_range _)

private theorem split_shortcut (N : ℕ) (f : ℕ → ℝ) :
    avg (2*N) (fun n => f (shortcut n)) =
      (avg N f + avg N (fun n => f (2+3*n))) / 2 := by
  have he (n : ℕ) : shortcut (2*n) = n := by unfold shortcut; split <;> omega
  have ho (n : ℕ) : shortcut (1+2*n) = 2+3*n := by unfold shortcut; split <;> omega
  rw [avg, Digit.split_sum, sum_range_succ _ 1, sum_range_one]
  simp only [Nat.zero_add, he, ho]
  rw [avg, avg, ← add_div, div_div, Nat.cast_mul, Nat.cast_ofNat, mul_comm (2:ℝ)]

/-- On the progression 2 modulo 3, at most a third of the first
B times 2^t inputs can lie below the iterate threshold. -/
private theorem odd_row (B t M : ℕ) (f : ℕ → ℝ) (hf : Label B f) :
    |avg (2^t*M) (fun n => f (2+3*n)) - avg (3*(2^t*M)) f| ≤
      Digit.total t 0 + 2 * ((B:ℝ) / M / 3) := by
  have hs : |avg (2^t*M) (fun n => f (shortcut^[t] (2+3*n))) -
      avg (3*(2^t*M)) (fun n => f (shortcut^[t] n))| ≤ Digit.total t 0 := by
    simpa only [Digit.sample, pow_one, avg, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      sum_range_one] using Digit.sample_transfer t 1 M 2 f hf.bound (by decide)
  have hN : ((B*2^t:ℕ):ℝ) / ((2^t*M:ℕ):ℝ) = (B:ℝ) / M := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_comm (B:ℝ),
      mul_div_mul_left _ _ (by positivity)]
  have hl : |avg (2^t*M) (fun n => f (2+3*n)) -
      avg (2^t*M) (fun n => f (shortcut^[t] (2+3*n)))| ≤ (B:ℝ) / M / 3 := by
    apply (initial_error (B*2^t/3) _ _ _ (fun _ => hf.bound _) (fun _ => hf.bound _)
      (fun n hn => (hf.iterate _ _ (by omega)).symm)).trans
    apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 3)
    rw [← mul_div_assoc, mul_div_cancel₀ _ (by norm_num : (3:ℝ) ≠ 0), ← hN]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast Nat.mul_div_le (B*2^t) 3
  have hr : |avg (3*(2^t*M)) (fun n => f (shortcut^[t] n)) -
      avg (3*(2^t*M)) f| ≤ (B:ℝ) / M / 3 := by
    apply (initial_error (B*2^t) _ _ _ (fun _ => hf.bound _) hf.bound (hf.iterate t)).trans_eq
    rw [Nat.cast_mul 3, Nat.cast_ofNat, mul_comm (3:ℝ), div_mul_eq_div_div, hN]
  have h := (abs_sub_le _ _ _).trans (add_le_add hl hs)
  exact ((abs_sub_le _ _ _).trans (add_le_add h hr)).trans_eq (by ring)

/-- Mean recurrence for a bounded label invariant from B onward.
The estimate also covers the empty interval. -/
theorem period_precise (B t M : ℕ) (f : ℕ → ℝ) (hf : Label B f) :
    |avg (2*(2^t*M)) f - (avg (2^t*M) f + avg (3*(2^t*M)) f)/2| ≤
      Digit.total t 0 / 2 + (B:ℝ) / M / 3 + (B:ℝ) / ((2*(2^t*M):ℕ):ℝ) := by
  have hs := initial_error B (2*(2^t*M)) f (fun n => f (shortcut n)) hf.bound
    (fun _ => hf.bound _) (fun n hn => (hf.step n hn).symm)
  rw [split_shortcut] at hs
  have h₁ := abs_le.mp hs
  have h₂ := abs_le.mp (odd_row B t M f hf)
  rw [abs_le]
  constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2]

/-- A common bound on the threshold error, independent of t. -/
theorem period (B t M : ℕ) (f : ℕ → ℝ) (hf : Label B f) :
    |avg (2*(2^t*M)) f - (avg (2^t*M) f + avg (3*(2^t*M)) f)/2| ≤
      Digit.total t 0 + 3*(B:ℝ)/M := by
  have hb : (B:ℝ) / ((2*(2^t*M):ℕ):ℝ) ≤ (B:ℝ) / M := by
    rw [← Nat.mul_assoc, Nat.cast_mul, div_mul_eq_div_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have hp : 1 ≤ (2:ℕ)*2^t := Nat.succ_le_of_lt (by positivity)
    exact div_le_self (Nat.cast_nonneg B) (by exact_mod_cast hp)
  apply (period_precise B t M f hf).trans
  rw [mul_div_assoc]
  linarith only [hb, Digit.total_nonneg t 0, show 0 ≤ (B:ℝ) / M by positivity]

end Collatz.Mean
