import Collatz.ClockTransfer
import Collatz.PassageStep

/-!
# One averaged step for additive clocks

A bounded test transports along the shortcut until a chosen threshold.
On a complete block expose k parities and then t more steps. Comparing
the joint count and endpoint laws allows the last t steps to be removed
from each comparison sample. Only the k-step clock shift is retained.
-/

namespace Collatz.Clock

open Finset Collatz.Passage

/-- At even inputs advance the clock by a, at odd inputs by a + b. -/
structure Test (R : ℕ) (a b : ℝ) (F : ℝ → ℕ → ℝ) : Prop where
  bound : ∀ z n, F z n ∈ Set.Icc (0:ℝ) 1
  step : ∀ z n, 2^R < n → F z n = F (z + (a + b * (n%2 : ℕ))) (shortcut n)

variable {R : ℕ} {a b : ℝ} {F : ℝ → ℕ → ℝ}

/-- No input before time t can reach the threshold in this range. -/
theorem Test.iterate (h : Test R a b F) (z : ℝ) (t n : ℕ) (hn : 2^(R+t) ≤ n) :
    F z n = F (z + (a*t + b*oddInputs t n)) (shortcut^[t] n) := by
  induction t generalizing n z with
  | zero => simp [oddInputs]
  | succ t ih =>
    rw [← Nat.add_assoc, pow_succ] at hn
    have hm : 2^(R+t) ≤ shortcut n := by
      unfold shortcut
      split <;> omega
    have ht : 2^R < n := by
      have hle := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right R t)
      have : 0 < (2:ℕ)^R := by positivity
      omega
    rw [h.step z n ht, ih _ _ hm, Function.iterate_succ_apply, oddInputs,
      Nat.cast_succ, Nat.cast_add]
    congr 1
    ring

/-- For a general sample, discarding the possible early landings costs
at most the fraction occupied by the first 2^(R+t) inputs. -/
theorem Test.avg_shift (h : Test R a b F) (z : ℝ) (t N : ℕ) :
    |avg N (F z) - avg N (fun n =>
      F (z + (a*t + b*oddInputs t n)) (shortcut^[t] n))| ≤ 2^(R+t) / (N:ℝ) := by
  unfold avg
  rw [← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N), ← sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b := ∑ n ∈ range N, if n < 2^(R+t) then (1:ℝ) else 0)
  · apply sum_le_sum
    intro n _
    by_cases hn : n < 2^(R+t)
    · rw [ite_eq_left hn, abs_sub_le_iff]
      have h₁ := h.bound z n
      have h₂ := h.bound (z + (a*t + b*oddInputs t n)) (shortcut^[t] n)
      constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2]
    · rw [ite_eq_right hn, h.iterate z t n (le_of_not_gt hn), sub_self, abs_zero]
  · rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have hsub : (range N).filter (fun n => n < 2^(R+t)) ⊆ range (2^(R+t)) :=
      fun _ hn => mem_range.mpr (mem_filter.mp hn).2
    exact_mod_cast (card_le_card hsub).trans_eq (card_range _)

private theorem trim_avg {N Q : ℕ} (f : ℕ → ℝ) (hf : ∀ n, f n ∈ Set.Icc (0:ℝ) 1)
    (hp : 0 < Q) (hl : Q ≤ N) :
    |avg N f - avg Q f| ≤ ((N-Q:ℕ):ℝ) / N := by
  have hc (n : ℕ) (hn : 0 < n) : avg n (fun i => 1 - f i) = 1 - avg n f := by
    simp only [avg, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one, sub_div,
      div_self (by positivity : (n:ℝ) ≠ 0)]
  have ht := avg_truncate N Q (fun i => 1 - f i)
    (fun i => ⟨sub_nonneg.mpr (hf i).2, sub_le_self _ (hf i).1⟩) hl
  rw [hc _ hp, hc _ (hp.trans_le hl)] at ht
  rw [abs_sub_le_iff]
  exact ⟨sub_le_iff_le_add'.mpr (avg_truncate N Q f hf hl), by linarith only [ht]⟩

private theorem fraction {d n k : ℕ} (hn : 0 < n) (hd : d * 2^k ≤ n) :
    (d:ℝ) / n ≤ 1 / (2:ℝ)^k := by
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast hd

/-- The outer average of a complete sample consists of exactly the
binary rows, with the clock shifted by each row's own odd count. -/
private theorem split_clock (a b z : ℝ) (F : ℝ → ℕ → ℝ) (k t M : ℕ) :
    avg (2^k*(2^t*M)) (fun n =>
      F (z + (a*(k+t:ℕ) + b*oddInputs (k+t) n)) (shortcut^[k+t] n)) =
    avg (2^k) (fun u => indexedSample t (oddInputs k u) M (shortcut^[k] u)
      (fun p => F (z + (a*k + b*oddInputs k u) + (a*t + b*p)))) := by
  rw [avg, Digit.split_sum, avg, Nat.cast_mul, mul_comm ((↑((2:ℕ)^k)):ℝ),
    div_mul_eq_div_div, sum_div]
  apply congrArg (fun y : ℝ => y / ((2^k:ℕ):ℝ))
  apply sum_congr rfl
  intro u _
  unfold indexedSample avg
  congr 1
  apply sum_congr rfl
  intro i _
  rw [oddInputs_add_steps, add_comm k t, Function.iterate_add_apply, oddInputs_lift,
    shortcut_lift, Nat.cast_add, Nat.cast_add]
  congr 1
  ring

private theorem clock_row (h : Test R a b F) (z : ℝ) (k t M g c : ℕ)
    (hm : 2^(R+k) ≤ M) (hg : g ≤ k) (hc : c < 3^g) :
    |indexedSample t g M c (fun p => F (z + (a*t + b*p))) -
      avg (3^g*(2^t*M)) (F z)| ≤ (∑ j ∈ range k, Digit.total t j) + 1 / (2:ℝ)^k := by
  have hd := (indexed_transfer t g M c (fun p => F (z + (a*t + b*p)))
    (fun _ => h.bound _) hc).trans
    (sum_le_sum_of_subset_of_nonneg (range_mono hg) (fun i _ _ => Digit.total_nonneg t i))
  have hp := (Nat.two_pow_pos _).trans_le hm
  have hb : 2^(R+t) * 2^k ≤ 3^g * (2^t*M) := by
    rw [add_comm R t, pow_add, mul_assoc, ← pow_add]
    exact (Nat.mul_le_mul_left _ hm).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have he : 2^(R+t) / ((3^g * (2^t*M) : ℕ) : ℝ) ≤ 1 / (2:ℝ)^k := by
    exact_mod_cast fraction (by positivity) hb
  have hs := (h.avg_shift z t (3^g*(2^t*M))).trans he
  rw [abs_sub_comm] at hs
  exact (abs_sub_le _ _ _).trans (add_le_add hd hs)

private theorem avg_close {N : ℕ} {f g : ℕ → ℝ} {d : ℝ}
    (hN : 0 < N) (h : ∀ n < N, |f n - g n| ≤ d) :
    |avg N f - avg N g| ≤ d := by
  unfold avg
  rw [← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N), ← sum_sub_distrib,
    div_le_iff₀ (by positivity)]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (s := range N) fun i hi => h i (mem_range.mp hi)).trans
  rw [sum_const, card_range, nsmul_eq_mul, mul_comm]

private theorem count_le (k u : ℕ) : oddInputs k u ≤ k := by
  induction k generalizing u with
  | zero => simp [oddInputs]
  | succ k ih =>
    rw [oddInputs]
    have := ih (shortcut u)
    omega

/-- A test of the additive clock at a first passage can be replaced by
a mixture over the fair k-bit count. The discrepancy is independent of
the test and the clock origin. -/
theorem clock_step (h : Test R a b F) (z : ℝ) (N k t M : ℕ)
    (hm : 2^(R+k) ≤ M) (hl : 2^k*(2^t*M) ≤ N) (hu : N < 2^k*(2^t*(M+1))) :
    |avg N (F z) - avg (2^k) (fun w =>
      avg (3^(oddInputs k w)*(2^t*M)) (F (z+(a*k+b*(oddInputs k w)))))| ≤
      3/(2:ℝ)^k + ∑ j ∈ range k, Digit.total t j := by
  let Q := 2^k*(2^t*M)
  have hM := (Nat.two_pow_pos _).trans_le hm
  have hp : 0 < Q := by unfold Q; positivity
  have hr : N-Q ≤ 2^k * 2^t := by
    rw [Nat.mul_succ, Nat.mul_add] at hu
    unfold Q
    omega
  have hz : 2^(R+(k+t)) * 2^k ≤ Q := by
    rw [add_comm R (k+t), pow_add, pow_add, mul_assoc _ (2^R), ← pow_add (2:ℕ) R k]
    unfold Q
    rw [← mul_assoc]
    exact Nat.mul_le_mul_left _ hm
  have hd : (N-Q) * 2^k ≤ N := by
    apply (Nat.mul_le_mul_right _ hr).trans
    rw [← pow_add]
    apply le_trans _ (hz.trans hl)
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))
  have h₁ := (trim_avg _ (h.bound z) hp hl).trans (fraction (hp.trans_le hl) hd)
  have hs : 2^(R+(k+t)) / (Q:ℝ) ≤ 1 / (2:ℝ)^k := by
    exact_mod_cast fraction hp hz
  have h₂ := (h.avg_shift z (k+t) Q).trans hs
  unfold Q at h₂
  rw [split_clock] at h₂
  apply (abs_sub_le _ _ _).trans
  refine (add_le_add (d := (∑ j ∈ range k, Digit.total t j) + 1 / (2:ℝ)^k)
    ((abs_sub_le _ _ _).trans (add_le_add h₁ h₂)) ?_).trans ?_
  · exact avg_close (Nat.two_pow_pos k) fun u hu' =>
      clock_row h _ k t M _ _ hm (count_le k u) (entry_lt k u hu')
  · exact le_of_eq (by ring)

end Collatz.Clock
