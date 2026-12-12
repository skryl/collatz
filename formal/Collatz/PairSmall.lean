import Collatz.PairMoments
import Collatz.PairBounds

/-!
# An initial stretch of fair steps for pairs with large offsets

The normalized square-root moment contracts to a bounded quantity in
time proportional to the offset's bit length. During the same steps
the expected count gap from a tie grows at most as the square root of
the elapsed time. Applying the basic tail estimate after this stretch
proves the small-offset estimate used in the arithmetic applications.
-/

namespace Collatz.Pair

/-- The additive error in the one-step contraction sums to at most 100. -/
theorem fair_moment_le (n : ℕ) (s : State) :
    fair step n moment s ≤ (99 / 100) ^ n * moment s + 100 := by
  have h := fair_contraction step n (f := moment) (r := 99 / 100) (B := 100)
    (by norm_num) (fun x => by linarith [moment_step x]) s
  linarith [show (0 : ℝ) ≤ (99 / 100) ^ n by positivity]

/-- The conditional second moment increases by at most one per step. -/
theorem fair_gap_sq_le (n : ℕ) (s : State) :
    fair step n (fun x => (x.1 : ℝ) ^ 2) s ≤ (s.1 : ℝ) ^ 2 + n := by
  simpa using fair_drift step n (f := fun x => (x.1 : ℝ) ^ 2) (a := 1) gap_sq_step_le s

private theorem sq_fair_le (n : ℕ) (f : State → ℝ) (s : State) :
    (fair step n f s) ^ 2 ≤ fair step n (fun x => f x ^ 2) s := by
  induction n generalizing s with
  | zero => exact le_rfl
  | succ n ih =>
    rw [fair_succ, fair_succ]
    linarith [ih (step s false), ih (step s true),
      sq_nonneg (fair step n f (step s false) - fair step n f (step s true))]

theorem fair_gap_le (n : ℕ) (s : State) :
    fair step n (fun x => (x.1 : ℝ)) s ≤ Real.sqrt ((s.1 : ℝ) ^ 2 + n) :=
  Real.le_sqrt_of_sq_le ((sq_fair_le n (fun x => (x.1 : ℝ)) s).trans (fair_gap_sq_le n s))

/-- Apply an n-step tail estimate after m initial steps. The starting
state is arbitrary, so the estimate may also be used on a later subtree. -/
theorem fair_tail_after {C : ℝ} (hC : 0 ≤ C) (m n : ℕ)
    (ht : ∀ x : State,
      Real.sqrt n * fair step n alive x ≤ C * (1 + x.1 + moment x)) (s : State) :
    Real.sqrt n * fair step (m + n) alive s ≤
      C * (1 + Real.sqrt ((s.1 : ℝ) ^ 2 + m) + ((99 / 100) ^ m * moment s + 100)) := by
  rw [fair_add, ← fair_mul_left]
  apply (fair_mono step m ht s).trans
  rw [fair_mul_left, fair_add_fun, fair_add_fun, fair_const]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add le_rfl (fair_gap_le m s)) (fair_moment_le m s)) hC

private theorem initial_decay (B : ℕ) (c : ℤ) (hc : c.natAbs ≤ 2 ^ B) :
    (99 / 100 : ℝ) ^ (100 * B) * moment (0, c) ≤ 1 := by
  have hc' : |(c : ℝ)| ≤ (2 : ℝ) ^ B := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast hc
  have hm : moment (0, c) ≤ (2 : ℝ) ^ B := by
    simp only [moment, z, pow_zero, div_one]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, hc'.trans ?_⟩
    exact le_self_pow₀ (one_le_pow₀ (by norm_num)) (by decide)
  calc
    _ ≤ (99 / 100 : ℝ) ^ (100 * B) * 2 ^ B := mul_le_mul_of_nonneg_left hm (by positivity)
    _ ≤ 1 := by
      rw [pow_mul, ← mul_pow]
      exact pow_le_one₀ (by positivity) (by norm_num)

/-- For equal initial counts, at most B bits of offset require only
100 B preliminary steps before applying the tail estimate. -/
theorem fair_tail_equal {C : ℝ} (hC : 0 ≤ C) (n : ℕ)
    (ht : ∀ x : State,
      Real.sqrt n * fair step n alive x ≤ C * (1 + x.1 + moment x))
    (B : ℕ) (hB : 0 < B) (c : ℤ) (hc : c.natAbs ≤ 2 ^ B) :
    Real.sqrt n * fair step (100 * B + n) alive (0, c) ≤ C * (112 * Real.sqrt B) := by
  apply (fair_tail_after hC (100 * B) n ht (0, c)).trans
  apply mul_le_mul_of_nonneg_left _ hC
  have h₁ : 1 ≤ Real.sqrt B := Real.one_le_sqrt.mpr (by exact_mod_cast hB)
  have h₁₀ : Real.sqrt (100 : ℝ) = 10 := by
    rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num
  simp only [Nat.cast_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add, Nat.cast_mul,
    Nat.cast_ofNat, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 100), h₁₀]
  linarith [initial_decay B c hc]

/-- Make the survival probability at most 1/d uniformly over the offset
and its bit length. The total running time is (100 + R²) B. -/
theorem smallOffsets_of_tailBound (ht : TailBound) : SmallOffsets := by
  obtain ⟨C, hC, ht⟩ := ht
  intro d hd
  obtain ⟨R, hR⟩ := exists_nat_gt (112 * (d : ℝ) * C)
  have hRp : 0 < (R : ℝ) := lt_trans (by positivity) hR
  have hr : 0 < R := by exact_mod_cast hRp
  refine ⟨100 + R ^ 2, by positivity, ?_⟩
  intro B hB c hc
  have h := fair_tail_equal hC.le (R ^ 2 * B) (ht _ (by positivity)) B hB c hc
  rw [Nat.cast_mul, Nat.cast_pow, Real.sqrt_mul (by positivity), Real.sqrt_sq hRp.le] at h
  rw [add_mul]
  apply (mul_le_mul_iff_right₀ (show 0 < (R : ℝ) * Real.sqrt B by positivity)).mp
  rw [mul_left_comm, mul_one]
  apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (d : ℝ))).trans
  calc
    (d : ℝ) * (C * (112 * Real.sqrt B)) = (112 * d * C) * Real.sqrt B := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hR.le (Real.sqrt_nonneg _)

end Collatz.Pair
