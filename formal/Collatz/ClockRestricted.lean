import Collatz.ClockStep

/-!
# Restricting the averaged clock step to a periodic event

An event of period 2^k selects complete binary rows. Remove the
possible early landings only once, before shifting the entire k+t
steps. The retained initial sample may still require all its first
k inputs to lie strictly above the landing threshold.
-/

namespace Collatz.Clock

open Finset Collatz.Passage

variable {R : ℕ} {a b : ℝ} {F : ℝ → ℕ → ℝ}

private theorem restricted_split (a b z : ℝ) (F : ℝ → ℕ → ℝ) (k t M : ℕ)
    (Q : ℕ → Prop) [DecidablePred Q] (hq : Function.Periodic Q (2^k)) :
    avg (2^k*(2^t*M)) (fun n => if Q n then
      F (z + (a*(k+t:ℕ) + b*oddInputs (k+t) n)) (shortcut^[k+t] n) else 0) =
    avg (2^k) (fun u => if Q u then indexedSample t (oddInputs k u) M (shortcut^[k] u)
      (fun p => F (z + (a*k + b*oddInputs k u) + (a*t + b*p))) else 0) := by
  rw [avg, Digit.split_sum, avg, Nat.cast_mul, mul_comm ((↑((2:ℕ)^k)):ℝ),
    div_mul_eq_div_div, sum_div]
  apply congrArg (fun y : ℝ => y / ((2^k:ℕ):ℝ))
  apply sum_congr rfl
  intro u _
  have hrow (i : ℕ) : Q (u+2^k*i) = Q u := by
    rw [Nat.mul_comm]
    exact hq.nat_mul i u
  by_cases hu : Q u
  · simp only [hrow, ite_eq_left hu]
    unfold indexedSample avg
    congr 1
    apply sum_congr rfl
    intro i _
    rw [oddInputs_add_steps, add_comm k t, Function.iterate_add_apply, oddInputs_lift,
      shortcut_lift, Nat.cast_add, Nat.cast_add]
    congr 1
    ring
  · simp [hrow, hu]

private theorem restricted_shift (h : Test R a b F) (z : ℝ) (k t L : ℕ)
    (Q : ℕ → Prop) [DecidablePred Q] :
    avg L (fun n => if Q n then
      F (z + (a*(k+t:ℕ) + b*oddInputs (k+t) n)) (shortcut^[k+t] n) else 0) -
    avg L (fun n => if Q n ∧ 2^(R+k) ≤ n then F z n else 0) ≤ 2^(R+(k+t)) / (L:ℝ) := by
  unfold avg
  rw [← sub_div, ← sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg L)
  apply le_trans (b := ∑ n ∈ range L, if n < 2^(R+(k+t)) then (1:ℝ) else 0)
  · apply sum_le_sum
    intro n _
    by_cases hn : n < 2^(R+(k+t))
    · rw [ite_eq_left hn]
      apply sub_le_self _ (by split; exact (h.bound z n).1; exact le_rfl) |>.trans
      split
      · exact (h.bound _ _).2
      · exact zero_le_one
    · have hnk : 2^(R+k) ≤ n := (Nat.pow_le_pow_right (by decide)
        (Nat.add_le_add_left (Nat.le_add_right k t) R)).trans (le_of_not_gt hn)
      simp only [ite_eq_right hn, hnk, and_true, h.iterate z (k+t) n (le_of_not_gt hn),
        sub_self, le_refl]
  · rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have hs : (range L).filter (fun n => n < 2^(R+(k+t))) ⊆ range (2^(R+(k+t))) :=
      fun _ hn => mem_range.mpr (mem_filter.mp hn).2
    exact_mod_cast (card_le_card hs).trans_eq (card_range _)

/-- In the child mixture, restrict to any event of the first k bits.
For the initial sample require both this event and enough size to
exclude early landings before time k. The error is uniform in the event. -/
theorem restricted_step (h : Test R a b F) (z : ℝ) (N k t M : ℕ)
    (hm : 2^(R+k) ≤ M) (hl : 2^k*(2^t*M) ≤ N) (hu : N < 2^k*(2^t*(M+1)))
    (Q : ℕ → Prop) [DecidablePred Q] (hq : Function.Periodic Q (2^k)) :
    avg (2^k) (fun w => if Q w then
      avg (3^(oddInputs k w)*(2^t*M)) (F (z+(a*k+b*(oddInputs k w)))) else 0) ≤
      avg N (fun n => if Q n ∧ 2^(R+k) ≤ n then F z n else 0) +
        (3/(2:ℝ)^k + ∑ j ∈ range k, Digit.total t j) := by
  let L := 2^k*(2^t*M)
  have hM := (Nat.two_pow_pos _).trans_le hm
  have hp : 0 < L := by unfold L; positivity
  have hz : 2^(R+(k+t)) * 2^k ≤ L := by
    rw [add_comm R (k+t), pow_add, pow_add, mul_assoc _ (2^R), ← pow_add (2:ℕ) R k]
    unfold L
    rw [← mul_assoc]
    exact Nat.mul_le_mul_left _ hm
  have hd : (N-L) * 2^k ≤ N := by
    have hr : N-L ≤ 2^k * 2^t := by
      rw [Nat.mul_succ, Nat.mul_add] at hu
      unfold L
      omega
    apply (Nat.mul_le_mul_right _ hr).trans
    rw [← pow_add]
    apply le_trans _ (hz.trans hl)
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))
  have hc : ((N-L:ℕ):ℝ) / N ≤ 1 / (2:ℝ)^k := by
    have hN := hp.trans_le hl
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast hd
  have hs : 2^(R+(k+t)) / (L:ℝ) ≤ 1 / (2:ℝ)^k := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast hz
  let W (n : ℕ) := if Q n ∧ 2^(R+k) ≤ n then F z n else 0
  let U (w : ℕ) := if Q w then indexedSample t (oddInputs k w) M (shortcut^[k] w)
    (fun p => F (z + (a*k + b*oddInputs k w) + (a*t + b*p))) else 0
  let T (w : ℕ) := if Q w then
    avg (3^(oddInputs k w)*(2^t*M)) (F (z+(a*k+b*(oddInputs k w)))) else 0
  have hW (n : ℕ) : W n ∈ Set.Icc (0:ℝ) 1 := by
    unfold W
    split
    · exact h.bound _ _
    · exact ⟨le_rfl, zero_le_one⟩
  have h₁ := (neg_le_abs _).trans ((trim_avg W hW hp hl).trans hc)
  have h₂ : avg (2^k) U - avg L W ≤ 1 / (2:ℝ)^k := by
    have ht := restricted_shift h z k t (2^k*(2^t*M)) Q
    rw [restricted_split _ _ _ _ _ _ _ Q hq] at ht
    exact ht.trans hs
  have h₃ : |avg (2^k) T - avg (2^k) U| ≤
      (∑ j ∈ range k, Digit.total t j) + 1 / (2:ℝ)^k := by
    apply avg_close (Nat.two_pow_pos k)
    intro w hw
    unfold T U
    by_cases he : Q w
    · rw [ite_eq_left he, ite_eq_left he, abs_sub_comm]
      exact clock_row h _ k t M _ _ hm (count_le k w) (entry_lt k w hw)
    · rw [ite_eq_right he, ite_eq_right he, sub_self, abs_zero]
      exact add_nonneg (sum_nonneg fun _ _ => Digit.total_nonneg _ _) (by positivity)
  change avg (2^k) T ≤ avg N W + _
  simp only [div_eq_mul_inv] at h₁ h₂ h₃ ⊢
  linarith only [h₁, h₂, (le_abs_self _).trans h₃]

end Collatz.Clock
