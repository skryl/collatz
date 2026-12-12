import Collatz.Parity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Exact odd-count moments and a Gaussian cosine bound

The two lifts of each binary residue have opposite next parities.
Pairing the lifts gives the fair two-point recursion for the centered
count. The fourth-order error estimate below is valid at every frequency.
-/

namespace Collatz.Clock

open Finset

/-- The two lifts of a residue give the two possible next counts. -/
theorem sum_oddInputs_step (k : ℕ) (f : ℕ → ℝ) :
    (∑ n ∈ range (2 ^ (k + 1)), f (oddInputs (k + 1) n)) =
      ∑ n ∈ range (2 ^ k), (f (oddInputs k n) + f (oddInputs k n + 1)) := by
  rw [pow_succ, Nat.mul_two, sum_range_add, ← sum_add_distrib]
  apply sum_congr rfl
  intro n _
  have hp : 3 ^ oddInputs k n % 2 = 1 := by
    rw [Nat.pow_mod, show 3 % 2 = 1 by decide, one_pow]
    decide
  have hl : oddInputs k (2 ^ k + n) = oddInputs k n := by
    simpa only [mul_one, Nat.add_comm n] using oddInputs_lift k n 1
  have ht : shortcut^[k] (2 ^ k + n) = shortcut^[k] n + 3 ^ oddInputs k n := by
    simpa only [mul_one, Nat.add_comm n] using shortcut_lift k n 1
  have h1 (m : ℕ) : oddInputs 1 m = m % 2 := by
    simp [oddInputs]
  rw [oddInputs_add_steps, oddInputs_add_steps, hl, ht, h1, h1]
  rcases Nat.mod_two_eq_zero_or_one (shortcut^[k] n) with he | he
  · rw [he, show (shortcut^[k] n + 3 ^ oddInputs k n) % 2 = 1 by omega, Nat.add_zero]
  · rw [he, show (shortcut^[k] n + 3 ^ oddInputs k n) % 2 = 0 by omega,
      add_comm]
    simp

/-- The centered odd-input count has second moment exactly k/4. -/
theorem oddInputs_centered_sum_sq (k : ℕ) :
    (∑ n ∈ range (2 ^ k), ((oddInputs k n : ℝ) - (k : ℝ) / 2) ^ 2) =
      (2 : ℝ) ^ k * ((k : ℝ) / 4) := by
  induction k with
  | zero => simp [oddInputs]
  | succ k ih =>
    rw [sum_oddInputs_step k (fun p => ((p : ℝ) - ((k + 1 : ℕ) : ℝ) / 2) ^ 2)]
    have h (p : ℕ) :
        ((p : ℝ) - ((k + 1 : ℕ) : ℝ) / 2) ^ 2 +
          (((p + 1 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) / 2) ^ 2 =
        2 * ((p : ℝ) - (k : ℝ) / 2) ^ 2 + 1/2 := by
      push_cast
      ring
    simp_rw [h]
    rw [sum_add_distrib, ← mul_sum, ih, sum_const, card_range, nsmul_eq_mul, pow_succ]
    push_cast
    ring

/-- The mean absolute deviation is at most half the square root of k. -/
theorem oddInputs_abs_mean_le_half (k : ℕ) :
    (∑ n ∈ range (2 ^ k), |(oddInputs k n : ℝ) - (k : ℝ) / 2|) /
      (2 : ℝ) ^ k ≤ Real.sqrt k / 2 := by
  have hc := sq_sum_le_card_mul_sum_sq (s := range (2 ^ k))
    (f := fun n => |(oddInputs k n : ℝ) - (k : ℝ) / 2|)
  simp only [sq_abs, oddInputs_centered_sum_sq, card_range, Nat.cast_pow, Nat.cast_ofNat] at hc
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow, div_pow, div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity)).2
  nlinarith only [hc]

theorem oddInputs_abs_mean_le (k : ℕ) :
    (∑ n ∈ range (2 ^ k), |(oddInputs k n : ℝ) - (k : ℝ) / 2|) /
      (2 : ℝ) ^ k ≤ Real.sqrt k := by
  exact (oddInputs_abs_mean_le_half k).trans (half_le_self (Real.sqrt_nonneg _))

private theorem cos_pair (θ v : ℝ) (k p : ℕ) :
    Real.cos (θ + v * ((p : ℝ) - ((k + 1 : ℕ) : ℝ) / 2)) +
    Real.cos (θ + v * (((p + 1 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) / 2)) =
      Real.cos (θ + v * ((p : ℝ) - (k : ℝ) / 2)) * (2 * Real.cos (v / 2)) := by
  push_cast
  rw [show θ + v * (p - ((k : ℝ) + 1) / 2) =
          (θ + v * (p - (k : ℝ) / 2)) - v / 2 by ring,
      show θ + v * ((p : ℝ) + 1 - ((k : ℝ) + 1) / 2) =
          (θ + v * (p - (k : ℝ) / 2)) + v / 2 by ring,
      Real.cos_sub, Real.cos_add (θ + v * (p - (k : ℝ) / 2))]
  ring

theorem oddInputs_cos_sum (k : ℕ) (θ v : ℝ) :
    (∑ n ∈ range (2 ^ k),
      Real.cos (θ + v * ((oddInputs k n : ℝ) - (k : ℝ) / 2))) =
      (2 : ℝ) ^ k * (Real.cos θ * Real.cos (v / 2) ^ k) := by
  induction k with
  | zero => simp [oddInputs]
  | succ k ih =>
    rw [sum_oddInputs_step k
      (fun p => Real.cos (θ + v * ((p : ℝ) - ((k + 1 : ℕ) : ℝ) / 2)))]
    simp_rw [cos_pair]
    rw [← sum_mul, ih, pow_succ, pow_succ (Real.cos _)]
    ring

theorem oddInputs_cos_mean (k : ℕ) (θ v : ℝ) :
    (∑ n ∈ range (2 ^ k),
      Real.cos (θ + v * ((oddInputs k n : ℝ) - (k : ℝ) / 2))) / (2 : ℝ) ^ k =
        Real.cos θ * Real.cos (v / 2) ^ k := by
  rw [oddInputs_cos_sum, mul_div_cancel_left₀ _ (by positivity)]

private theorem sin_sq_error (z : ℝ) : z ^ 2 - Real.sin z ^ 2 ≤ z ^ 4 / 3 := by
  have ha : |z + Real.sin z| ≤ 2 * |z| := by
    rw [two_mul]
    exact (abs_add_le _ _).trans (add_le_add le_rfl Real.abs_sin_le_abs)
  calc
    z ^ 2 - Real.sin z ^ 2 = (z - Real.sin z) * (z + Real.sin z) := by ring
    _ ≤ |(z - Real.sin z) * (z + Real.sin z)| := le_abs_self _
    _ ≤ |z| ^ 3 / 6 * (2 * |z|) := by
      rw [abs_mul]
      exact mul_le_mul (Real.abs_sub_sin_le _) ha (abs_nonneg _) (by positivity)
    _ = |z| ^ 4 / 3 := by ring
    _ = z ^ 4 / 3 := by rw [← abs_pow, abs_of_nonneg (by positivity : 0 ≤ z ^ 4)]

private theorem exp_neg_quadratic (z : ℝ) (hz : 0 ≤ z) :
    Real.exp (-z) ≤ 1 - z + z ^ 2 := by
  have hu := mul_le_mul_of_nonneg_right (Real.add_one_le_exp z) (Real.exp_nonneg (-z))
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hu
  have hl := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-z)) hz
  linarith only [hu, hl]

/-- A global fourth-order comparison, with no restriction on frequency. -/
theorem cos_half_exp_error (v : ℝ) :
    |Real.cos (v / 2) - Real.exp (-(v ^ 2 / 8))| ≤ v ^ 4 / 64 := by
  have lo : 1 - (v / 2) ^ 2 / 2 ≤ Real.cos (v / 2) :=
    Real.one_sub_sq_div_two_le_cos
  have co : Real.cos (v / 2) = 1 - 2 * Real.sin (v / 4) ^ 2 := by
    rw [← Real.cos_two_mul_eq_one_sub, show 2 * (v / 4) = v / 2 by ring]
  apply abs_le.mpr
  constructor
  · linarith only [lo, exp_neg_quadratic (v ^ 2 / 8) (by positivity)]
  · linarith only [co, sin_sq_error (v / 4), Real.add_one_le_exp (-(v ^ 2 / 8)),
      show 0 ≤ v ^ 4 by positivity]

private theorem powers_error {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (k : ℕ) :
    |a ^ k - b ^ k| ≤ k * |a - b| := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      |a ^ (k + 1) - b ^ (k + 1)| =
          |(a ^ k - b ^ k) * a + b ^ k * (a - b)| := by
            rw [pow_succ, pow_succ]
            congr 1
            ring
      _ ≤ |(a ^ k - b ^ k) * a| + |b ^ k * (a - b)| := abs_add_le _ _
      _ ≤ (k : ℝ) * |a - b| * 1 + 1 * |a - b| := by
        rw [abs_mul, abs_mul, abs_pow]
        exact add_le_add (mul_le_mul ih ha (abs_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_right (pow_le_one₀ (abs_nonneg _) hb) (abs_nonneg _))
      _ = ((k + 1 : ℕ) : ℝ) * |a - b| := by push_cast; ring

theorem cos_pow_gaussian_error (k : ℕ) (v : ℝ) :
    |Real.cos (v / 2) ^ k - Real.exp (-(v ^ 2 * k) / 8)| ≤
      1 / 64 * k * v ^ 4 := by
  have hb : |Real.exp (-(v ^ 2 / 8))| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact neg_nonpos.mpr (by positivity)
  rw [show -(v ^ 2 * (k : ℝ)) / 8 = k * (-(v ^ 2 / 8)) by ring, Real.exp_nat_mul]
  calc
    _ ≤ (k : ℝ) * |Real.cos (v / 2) - Real.exp (-(v ^ 2 / 8))| :=
      powers_error (Real.abs_cos_le_one _) hb k
    _ ≤ (k : ℝ) * (v ^ 4 / 64) :=
      mul_le_mul_of_nonneg_left (cos_half_exp_error _) (by positivity)
    _ = _ := by ring

/-- Uniform real characteristic-function estimate for the centered odd count.
The phase and both frequency factors are arbitrary. -/
theorem oddInputs_cos_error (k : ℕ) (u θ γ : ℝ) :
    |(∑ n ∈ range (2 ^ k),
         Real.cos (θ + u * γ * ((oddInputs k n : ℝ) - (k : ℝ) / 2))) / (2 : ℝ) ^ k
      - Real.cos θ * Real.exp (-((u * γ) ^ 2 * k) / 8)| ≤
      1 / 64 * k * (u * γ) ^ 4 := by
  rw [oddInputs_cos_mean, ← mul_sub, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans
    (cos_pow_gaussian_error k (u * γ))

end Collatz.Clock
