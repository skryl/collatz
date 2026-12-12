import Collatz.HarmonicBase

/-!
# Prefix estimates for the ternary progression

On a complete binary period, the early parities give exact cancellation
on averaging over the three translates. The remaining parities are a
single bounded test of the endpoint, to which the digit estimate applies.
Neither bound depends on the length of the parity average.
-/

namespace Collatz.Harmonic

open Finset Filter

/-- The centered weight of the progression 2 modulo 3. -/
noncomputable def weight (n : ℕ) : ℝ := (if n % 3 = 2 then 3 else 0) - 1

theorem error_eq_weight (m n : ℕ) : error m n = weight n * f m n := by
  rw [error, weight, sub_mul, one_mul]

theorem error_bound (m n : ℕ) : |error m n| ≤ 2 := by
  have h : |weight n| ≤ 2 := by unfold weight; split <;> norm_num
  rw [error_eq_weight, abs_mul]
  exact (mul_le_mul h (f_bound m n) (abs_nonneg _) (by norm_num)).trans_eq (mul_one _)

theorem weight_triplet (t n : ℕ) :
    weight n + weight (n + 2^t) + weight (n + 2^t * 2) = 0 := by
  have hc : (2^t:ℕ).Coprime 3 := Nat.Coprime.pow_left t (by decide)
  have hn : (2^t:ℕ) % 3 ≠ 0 := by
    intro h
    have hh := hc.symm.dvd_of_dvd_mul_left
      (show 3 ∣ 2^t * 1 by rw [mul_one]; exact Nat.dvd_of_mod_eq_zero h)
    omega
  have hp : (2^t:ℕ) % 3 = 1 ∨ (2^t:ℕ) % 3 = 2 := by omega
  have hr : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  unfold weight
  rw [Nat.add_mod, Nat.add_mod n (2^t*2), Nat.mul_mod]
  rcases hp with hp|hp <;> rcases hr with hr|hr|hr <;> norm_num [hp, hr]

/-- Exact cancellation for any function determined by the first t parity bits. -/
theorem weighted_periodic (t M : ℕ) (g : ℕ → ℝ)
    (hg : ∀ r z : ℕ, g (r + 2^t*z) = g r) :
    (∑ n ∈ range (3*(2^t*M)), weight n * g n) = 0 := by
  rw [Nat.mul_left_comm, Digit.split_sum]
  apply sum_eq_zero
  intro r _
  simp_rw [hg]
  rw [← sum_mul, Digit.split_sum, sum_comm]
  apply mul_eq_zero_of_left
  apply sum_eq_zero
  intro j _
  rw [sum_range_succ _ 2, sum_range_succ _ 1, sum_range_one]
  convert weight_triplet t (r + 2^t*(3*j)) using 1
  ring_nf

/-- Evaluation of the centered weight on any initial interval of length 3P. -/
theorem weighted_sum (P : ℕ) (g : ℕ → ℝ) :
    (∑ n ∈ range (3*P), weight n * g n) =
      3 * (∑ i ∈ range P, g (2+3*i)) - ∑ n ∈ range (3*P), g n := by
  simp_rw [weight, sub_mul, one_mul]
  rw [sum_sub_distrib, Digit.split_sum, sum_range_succ _ 2, sum_range_succ _ 1,
    sum_range_one]
  simp only [Nat.add_mul_mod_self_left]
  norm_num [mul_sum]

/-- Transfer for a signed sum on a whole number of binary periods. -/
theorem weighted_endpoint (t M : ℕ) (hM : 0 < M) (g : ℕ → ℝ)
    (hg : ∀ n, g n ∈ Set.Icc (0:ℝ) 1) :
    |∑ n ∈ range (3*(2^t*M)), weight n * g (shortcut^[t] n)| ≤
      ((3*(2^t*M):ℕ):ℝ) * Digit.total t 0 := by
  let P := 2^t*M
  have hP : (0:ℝ) < P := by unfold P; positivity
  have hs : |(∑ i ∈ range P, g (shortcut^[t] (2+3*i))) / P -
      (∑ n ∈ range (3*P), g (shortcut^[t] n)) / ((3*P:ℕ):ℝ)| ≤ Digit.total t 0 := by
    simpa only [Digit.sample, Passage.avg, pow_one, P, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat, sum_range_one] using Digit.sample_transfer t 1 M 2 g hg (by decide)
  rw [weighted_sum P (fun n => g (shortcut^[t] n))]
  rw [Nat.cast_mul 3, Nat.cast_ofNat] at hs ⊢
  have he (x y : ℝ) : 3*x - y = (3*P) * (x/P - y/(3*P)) := by
    field_simp
  rw [he, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 3 * P)]
  exact mul_le_mul_of_nonneg_left hs (by positivity)

/-- Cut the odd-input count at t, also when the requested clock ends earlier. -/
theorem cut_count (m t n : ℕ) :
    oddInputs m n = oddInputs (min m t) n + oddInputs (m-t) (shortcut^[t] n) := by
  rcases le_total m t with h|h
  · rw [min_eq_left h, Nat.sub_eq_zero_of_le h, oddInputs, add_zero]
  · rw [min_eq_right h, ← oddInputs_add_steps, Nat.add_sub_of_le h]

/-- Early observations cancel, and the factor two in the remainder
comes from the signed parity normalization. -/
theorem period_bound (t M m : ℕ) (hM : 0 < M) :
    |∑ n ∈ range (3*(2^t*M)), error m n| ≤
      2 * ((3*(2^t*M):ℕ):ℝ) * Digit.total t 0 := by
  let g (n : ℕ) := (2 * (oddInputs (min m t) n:ℝ) - m) / m
  let h (n : ℕ) := (oddInputs (m-t) n:ℝ) / m
  have hg (r z : ℕ) : g (r + 2^t*z) = g r := by
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (min_le_right m t)
    have hl : 2^t*z = 2^(min m t)*(2^d*z) := by
      rw [← mul_assoc, ← pow_add, ← hd]
    unfold g
    rw [hl, oddInputs_lift]
  have hh (n : ℕ) : h n ∈ Set.Icc (0:ℝ) 1 := by
    unfold h
    refine ⟨by positivity, ?_⟩
    by_cases hm : m = 0
    · simp [hm]
    exact (div_le_one (by positivity : (0:ℝ) < m)).mpr
      (Nat.cast_le.mpr ((Clock.count_le _ _).trans (Nat.sub_le _ _)))
  have he (n : ℕ) :
      error m n = weight n * g n + 2 * (weight n * h (shortcut^[t] n)) := by
    rw [error_eq_weight, f, Bias.excess, cut_count m t, Nat.cast_add]
    unfold g h
    ring
  simp_rw [he, sum_add_distrib, ← mul_sum, weighted_periodic t M g hg, zero_add]
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2), mul_assoc]
  exact mul_le_mul_of_nonneg_left (weighted_endpoint t M hM h hh) (by norm_num)

/-- Allow an incomplete period at the right end of the prefix. -/
theorem prefix_period (t M N m : ℕ) (hM : 0 < M)
    (hl : 2^t*M ≤ N/3) (hu : N/3 < 2^t*(M+1)) :
    |∑ n ∈ range N, error m n| ≤ 2 * N * (Digit.total t 0 + 1 / M) := by
  let P := 3*(2^t*M)
  have hP : P ≤ N := by unfold P; omega
  have htail : ((N-P:ℕ):ℝ) ≤ (N:ℝ) / M := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr hM : (0:ℝ) < M)]
    have hlen : N-P ≤ 3*2^t := by
      rw [Nat.mul_succ] at hu
      unfold P
      omega
    have hmul : (N-P)*M ≤ N := (Nat.mul_le_mul_right M hlen).trans (by rw [mul_assoc]; exact hP)
    exact_mod_cast hmul
  have ht : |∑ z ∈ range (N-P), error m (P+z)| ≤ 2 * ((N:ℝ)/M) := by
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _ ∈ range (N-P), (2:ℝ) := sum_le_sum fun _ _ => error_bound _ _
      _ ≤ _ := by
        rw [sum_const, card_range, nsmul_eq_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left htail (by norm_num)
  calc
    _ = |(∑ n ∈ range P, error m n) + ∑ z ∈ range (N-P), error m (P+z)| := by
      rw [← sum_range_add, Nat.add_sub_of_le hP]
    _ ≤ 2 * (P:ℝ) * Digit.total t 0 + 2 * ((N:ℝ)/M) :=
      (abs_add_le _ _).trans (add_le_add (period_bound t M m hM) ht)
    _ ≤ 2 * (N:ℝ) * Digit.total t 0 + 2 * ((N:ℝ)/M) := by
      gcongr
      exact Digit.total_nonneg _ _
    _ = _ := by ring

/-- Uniform cancellation of the progression error on long prefixes.
The estimate includes m = 0, with division by zero interpreted in ℝ. -/
theorem prefix_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ m : ℕ,
      |∑ n ∈ range N, error m n| ≤ C * N / (N.log2:ℝ)^4 := by
  obtain ⟨N₀, hs⟩ := Mean.schedule 0
  refine ⟨32, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop (3*N₀+6)] with N hN
  intro m
  let R := 2*(N/3)
  have hr : N₀ ≤ R := by unfold R; omega
  obtain ⟨t,M,hM,hl,hu,he⟩ := hs R hr
  have hdiv : R/2 = N/3 := by unfold R; omega
  rw [hdiv] at hl hu
  have hcost : Digit.total t 0 + 1 / M ≤ 1 / (R.log2:ℝ)^4 := by
    apply le_trans _ he
    apply add_le_add_right
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have hr₂ : 2 ≤ R := by unfold R; omega
  have hn₂ : N ≤ 2*R := by unfold R; omega
  have hr₀ : 0 < R.log2 := (Nat.le_log2 (by omega)).mpr hr₂
  have hn₀ : 0 < N.log2 := (Nat.le_log2 (by omega)).mpr (by omega)
  have hlog : N.log2 ≤ 2 * R.log2 := by
    have hh : N.log2 ≤ (2*R).log2 :=
      (Nat.le_log2 (by omega)).mpr ((Nat.log2_self_le (by omega)).trans hn₂)
    rw [Nat.log2_two_mul (by omega)] at hh
    omega
  have hratio : (N.log2:ℝ)^4 ≤ 16 * (R.log2:ℝ)^4 := by
    have hh : (N.log2:ℝ) ≤ 2 * R.log2 := by exact_mod_cast hlog
    apply (pow_le_pow_left₀ (by positivity) hh 4).trans_eq
    ring
  calc
    _ ≤ 2 * N * (Digit.total t 0 + 1 / M) := prefix_period t M N m hM hl hu
    _ ≤ 2 * N * (1 / (R.log2:ℝ)^4) := mul_le_mul_of_nonneg_left hcost (by positivity)
    _ ≤ _ := by
      rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
      exact (mul_le_mul_of_nonneg_left hratio (by positivity : (0:ℝ) ≤ 2*N)).trans_eq (by ring)

end Collatz.Harmonic
