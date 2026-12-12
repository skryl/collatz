import Collatz.Digit
import Mathlib.Algebra.BigOperators.Field

/-!
# Finite estimates for the number of ones in a binary word

Split off the lowest bit to compute the second moment and to telescope
the probability of seeing a prescribed number of ones across lengths.
-/

namespace Collatz.Digit

open Finset

/-- Average a function of the count by grouping words with the same count. -/
theorem mass_average (n : ℕ) (f : ℕ → ℝ) :
    (∑ p ∈ range (n+1), mass n p * f p) =
    (∑ w ∈ range (2^n), f (ones n w)) / 2^n := by
  have hm : ∀ w ∈ range (2^n), ones n w ∈ range (n+1) :=
    fun w _ => mem_range.mpr (Nat.lt_succ_of_le (ones_le n w))
  rw [← sum_fiberwise_of_maps_to' hm f]
  simp only [mass, div_mul_eq_mul_div, sum_const, nsmul_eq_mul, sum_div]

theorem mass_sum (n : ℕ) : (∑ p ∈ range (n+1), mass n p) = 1 := by
  simpa [sum_const, nsmul_eq_mul, div_self (by positivity : (2:ℝ)^n ≠ 0)] using
    mass_average n (fun _ => 1)

private theorem split_sum (f : ℕ → ℝ) (m : ℕ) :
    ∑ w ∈ range (2*m), f w =
      (∑ w ∈ range m, f (2*w)) + ∑ w ∈ range m, f (2*w+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ, sum_range_succ]
    ring

/-- Expose one fair bit before averaging over the other n bits. -/
theorem mass_step (n : ℕ) (f : ℕ → ℝ) :
    (∑ p ∈ range (n+1+1), mass (n+1) p * f p) =
    (∑ p ∈ range (n+1), mass n p * (f p + f (p+1))) / 2 := by
  rw [mass_average, mass_average n (fun p => f p + f (p+1))]
  have he (w : ℕ) : ones (n+1) (2*w) = ones n w := by
    rw [ones, show 2 * w % 2 = 0 by omega, show 2 * w / 2 = w by omega, zero_add]
  have ho (w : ℕ) : ones (n+1) (2*w+1) = ones n w + 1 := by
    rw [ones, show (2*w+1)%2 = 1 by omega, show (2*w+1)/2 = w by omega, Nat.add_comm]
  rw [pow_succ' (2:ℕ), split_sum, div_div, pow_succ]
  simp only [he, ho, sum_add_distrib]

private theorem mass_indicator (n p : ℕ) :
    (∑ i ∈ range (n+1), mass n i * (if i = p then 1 else 0)) = mass n p := by
  rw [mass_average n (fun i => if i = p then 1 else 0), ← sum_filter]
  simp [mass]

/-- Each next bit lowers the cumulative probability through p
by exactly half the current mass at p. -/
theorem mass_spacer (l p : ℕ) : (∑ t ∈ range l, mass t p) ≤ 2 := by
  let f : ℕ → ℝ := fun i => if i ≤ p then 1 else 0
  let c : ℕ → ℝ := fun t => ∑ i ∈ range (t+1), mass t i * f i
  have step (t : ℕ) : c (t+1) = c t - mass t p / 2 := by
    have hf (i : ℕ) : f i + f (i+1) = f i + f i - (if i = p then 1 else 0) := by
      unfold f
      split_ifs <;> first | omega | ring
    unfold c
    rw [mass_step]
    simp only [hf, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, mass_indicator]
    ring
  have total : (∑ t ∈ range l, mass t p) + 2 * c l = 2 := by
    induction l with
    | zero => simp [c, f, mass, ones]
    | succ l ih =>
      rw [sum_range_succ, step]
      linarith only [ih]
  have hn : 0 ≤ c l := by
    exact sum_nonneg fun i _ => mul_nonneg (mass_nonneg l i) (by unfold f; split <;> norm_num)
  linarith only [total, hn]

/-- The variance of the number of ones, after doubling the centered count. -/
theorem mass_second_moment (n : ℕ) :
    (∑ p ∈ range (n+1), mass n p * (2*(p:ℝ)-n)^2) = (n:ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [mass_step n (fun p => (2*(p:ℝ)-↑(n+1:ℕ))^2)]
    have he (p : ℕ) :
        mass n p * ((2*(p:ℝ)-↑(n+1:ℕ))^2 + (2*↑(p+1:ℕ)-↑(n+1:ℕ))^2) =
        2 * (mass n p * (2*(p:ℝ)-n)^2) + 2 * mass n p := by
      push_cast
      ring
    simp only [he, sum_add_distrib, ← mul_sum, ih, mass_sum]
    rw [Nat.cast_succ]
    ring

/-- A strict excursion past the truncated threshold costs at least nL
in the second moment. All divisions in this step are natural divisions. -/
private theorem excursion_cost {n L p : ℕ} (hL : 0 < L) (hn : L^9 ≤ n)
    (hp : n + n/L^4 < 2*p ∨ 2*p + n/L^4 < n) :
    (L:ℝ) * n ≤ (2*(p:ℝ) - n)^2 := by
  let u := n / L^4 + 1
  have hu : n < u * L^4 := (Nat.div_lt_iff_lt_mul (Nat.pow_pos hL)).mp (by unfold u; omega)
  have hd : L * n ≤ u^2 := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := 8) hL)
    calc
      L * n * L^8 = L^9 * n := by ring
      _ ≤ n * n := Nat.mul_le_mul_right _ hn
      _ ≤ (u * L^4) * (u * L^4) := Nat.mul_le_mul hu.le hu.le
      _ = u^2 * L^8 := by ring
  have hcost : (L:ℝ) * n ≤ (u:ℝ)^2 := by exact_mod_cast hd
  apply hcost.trans
  rw [sq_le_sq, abs_of_nonneg (Nat.cast_nonneg u)]
  rcases hp with h | h
  · apply le_trans _ (le_abs_self _)
    apply (le_sub_iff_add_le).mpr
    exact_mod_cast (show u+n ≤ 2*p by unfold u; omega)
  · apply le_trans _ (neg_le_abs _)
    rw [neg_sub]
    apply (le_sub_iff_add_le).mpr
    exact_mod_cast (show u+2*p ≤ n by unfold u; omega)

/-- A second-moment tail bound at the integer threshold n/L^4. -/
theorem mass_tail (n L : ℕ) (hL : 3 ≤ L) (hn : L^10 ≤ n) :
    (∑ p ∈ (range (n+1)).filter (fun p => n + n/L^4 < 2*p ∨ 2*p + n/L^4 < n),
      mass n p) ≤ 1/(L:ℝ) := by
  have hl : 0 < L := by omega
  have hn' : L^9 ≤ n := (Nat.pow_le_pow_right hl (by decide : 9 ≤ 10)).trans hn
  have hn₀ : 0 < n := (Nat.pow_pos hl).trans_le hn
  apply (le_div_iff₀ (by positivity : 0 < (L:ℝ))).mpr
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (n:ℝ))
  rw [mul_assoc, one_mul, sum_mul]
  apply le_trans _ (mass_second_moment n).le
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (filter_subset
    (fun p => n + n/L^4 < 2*p ∨ 2*p + n/L^4 < n) (range (n+1)))
    (fun i _ _ => mul_nonneg (mass_nonneg n i) (sq_nonneg _)))
  exact sum_le_sum fun p hp =>
    mul_le_mul_of_nonneg_left (excursion_cost hl hn' (mem_filter.mp hp).2) (mass_nonneg n p)

end Collatz.Digit
