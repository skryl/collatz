import Collatz.Pair
import Mathlib.Tactic.FieldSimp

/-!
# One-step moments of two Collatz paths

The absolute offset divided by the larger slope can be large, but its
square-root moment contracts on averaging over the next binary digit.
Weighting by a geometric function of the count gap keeps this contraction
and makes the additive error small at large gaps.
-/

namespace Collatz.Pair

private theorem three_pow_odd (k : ℕ) : (3 : ℤ) ^ k % 2 = 1 := by
  induction k with
  | zero => norm_num
  | succ k _ => rw [pow_succ]; omega

private theorem cast_half {x : ℤ} (h : x % 2 = 0) :
    ((x / 2 : ℤ) : ℝ) = (x : ℝ) / 2 := by
  have h' : x / 2 * 2 = x := by omega
  exact (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).mpr (by exact_mod_cast h')

/-- A fresh even digit halves the normalized offset, up to a correction
when the other path uses the odd branch. -/
theorem z_step_false (s : State) :
    z (step s false) = (1 / 2) * z s +
      if s.2 % 2 = 0 then 0 else 1 / (2 * 3 ^ (s.1 + 1)) := by
  rcases s with ⟨k, c⟩
  by_cases h : c % 2 = 0
  · simp [step, z, h, cast_half h]
    ring
  · have h' : (3 * c + 1) % 2 = 0 := by omega
    simp [step, z, h, cast_half h', pow_succ]
    field_simp

/-- For a fresh odd digit with equal counts and opposite parities,
the two members exchange order, accounting for the negative coefficient. -/
theorem z_step_true (s : State) :
    z (step s true) =
      if s.2 % 2 = 0 then (3 / 2) * z s + (1 / 3 ^ s.1 - 1) / 2
      else if s.1 = 0 then (-1 / 2) * z s + 1 / 6
      else (3 / 2) * z s + (-1 / 2) := by
  rcases s with ⟨k, c⟩
  by_cases h : c % 2 = 0
  · have h' : (3 * c + 1 - (3 : ℤ) ^ k) % 2 = 0 := by
      have := three_pow_odd k
      omega
    simp [step, z, h, cast_half h']
    field_simp
    ring
  · cases k with
    | zero =>
      have h' : (1 - 3 * c) % 2 = 0 := by omega
      simp [step, z, h, cast_half h']
      ring
    | succ k =>
      have h' : (c - (3 : ℤ) ^ k) % 2 = 0 := by
        have := three_pow_odd k
        omega
      simp [step, z, h, cast_half h', pow_succ]
      field_simp
      ring

/-- An affine update with bounded additive error gives an additive
error of at most one in the square-root bound. -/
private theorem sqrt_affine (x a b t : ℝ)
    (ha : |a| ≤ t ^ 2) (hb : |b| ≤ 1) (ht : 0 ≤ t) :
    Real.sqrt |a * x + b| ≤ t * Real.sqrt |x| + 1 := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  calc
    |a * x + b| ≤ |a * x| + |b| := abs_add_le _ _
    _ ≤ t ^ 2 * |x| + 1 := by
      rw [abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right ha (abs_nonneg _)) hb
    _ ≤ (t * Real.sqrt |x| + 1) ^ 2 := by
      rw [add_sq, mul_pow, Real.sq_sqrt (abs_nonneg x)]
      linarith [show 0 ≤ t * Real.sqrt |x| by positivity]

theorem moment_nonneg (s : State) : 0 ≤ moment s := Real.sqrt_nonneg _

/-- The even branch has square-root coefficient at most 0.708. -/
theorem moment_step_false (s : State) :
    moment (step s false) ≤ (708 / 1000) * moment s + 1 := by
  unfold moment
  rw [z_step_false]
  apply sqrt_affine _ _ _ _ (by norm_num) _ (by norm_num)
  split
  · norm_num
  · rw [abs_of_nonneg (by positivity)]
    have h : (1 : ℝ) ≤ 3 ^ (s.1 + 1) := one_le_pow₀ (by norm_num)
    exact div_le_self (by norm_num) (by linarith)

/-- The odd branch has square-root coefficient at most 1.225. -/
theorem moment_step_true (s : State) :
    moment (step s true) ≤ (1225 / 1000) * moment s + 1 := by
  unfold moment
  rw [z_step_true]
  split
  · apply sqrt_affine _ _ _ _ (by norm_num) _ (by norm_num)
    have h : (1 : ℝ) ≤ 3 ^ s.1 := one_le_pow₀ (by norm_num)
    have h₁ : (1 : ℝ) / 3 ^ s.1 ≤ 1 := div_le_self (by norm_num) h
    have h₀ : 0 ≤ (1 : ℝ) / 3 ^ s.1 := by positivity
    rw [abs_le]
    constructor <;> linarith
  · split <;> apply sqrt_affine <;> norm_num

/-- One fair bit contracts the normalized square-root moment. -/
theorem moment_step (s : State) :
    (moment (step s false) + moment (step s true)) / 2 ≤
      (99 / 100) * moment s + 1 := by
  linarith [moment_step_false s, moment_step_true s, moment_nonneg s]

/-- The square-root moment with a geometric weight on the count gap. -/
noncomputable def W (s : State) : ℝ := (9 / 10) ^ s.1 * moment s

theorem W_nonneg (s : State) : 0 ≤ W s :=
  mul_nonneg (by positivity) (moment_nonneg s)

theorem W_le_moment (s : State) : W s ≤ moment s :=
  mul_le_of_le_one_left (moment_nonneg s) (pow_le_one₀ (by norm_num) (by norm_num))

/-- The weighted moment also contracts. In the mixed parity case at
positive gap the coefficient before averaging is bounded by
0.9 * 0.708 + 1.225 / 0.9, which is less than 1.999. -/
theorem W_step (s : State) :
    (W (step s false) + W (step s true)) / 2 ≤
      (9995 / 10000) * W s + (9 / 10) ^ (s.1 - 1) := by
  rcases s with ⟨_ | k, c⟩
  · have hw : W (0, c) = moment (0, c) := by simp [W]
    rw [hw]
    simp only [Nat.zero_sub, pow_zero]
    linarith [W_le_moment (step (0, c) false), W_le_moment (step (0, c) true),
      moment_step (0, c), moment_nonneg (0, c)]
  · have hp : (0 : ℝ) ≤ (9 / 10) ^ k := by positivity
    have h₀ := moment_nonneg (k + 1, c)
    by_cases hc : c % 2 = 0
    · have hf : (step (k + 1, c) false).1 = k + 1 := by simp [step, hc]
      have ht : (step (k + 1, c) true).1 = k + 1 := by simp [step, hc]
      simp only [W, hf, ht, Nat.add_sub_cancel, pow_succ]
      linarith only [hp, mul_nonneg hp h₀,
        mul_le_mul_of_nonneg_left (moment_step (k + 1, c)) hp]
    · have hf : (step (k + 1, c) false).1 = k + 1 + 1 := by simp [step, hc]
      have ht : (step (k + 1, c) true).1 = k := by simp [step, hc]
      simp only [W, hf, ht, Nat.add_sub_cancel, pow_succ]
      linarith only [hp, mul_nonneg hp h₀,
        mul_le_mul_of_nonneg_left (moment_step_false (k + 1, c)) hp,
        mul_le_mul_of_nonneg_left (moment_step_true (k + 1, c)) hp]

/-- Opposite parities add exactly one to the conditional second
moment of the count gap, even at a tie. -/
theorem gap_sq_step (s : State) :
    (((step s false).1 : ℝ) ^ 2 + ((step s true).1 : ℝ) ^ 2) / 2 =
      (s.1 : ℝ) ^ 2 + if s.2 % 2 = 0 then 0 else 1 := by
  rcases s with ⟨_ | k, c⟩ <;> by_cases h : c % 2 = 0 <;> simp [step, h]
  all_goals ring

theorem gap_sq_step_le (s : State) :
    (((step s false).1 : ℝ) ^ 2 + ((step s true).1 : ℝ) ^ 2) / 2 ≤
      (s.1 : ℝ) ^ 2 + 1 := by
  rw [gap_sq_step]
  split <;> linarith

end Collatz.Pair
