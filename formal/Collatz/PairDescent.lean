import Collatz.PairExit
import Collatz.PairMoments

/-!
# Descending through several count-gap intervals

Each stage has a deterministic time budget and a probability at least
one third of reaching the next boundary within it. After an early exit
we continue from the new state with *all* unused steps. A linear error
in the offset moment increases by at most its slope per elapsed step.
-/

namespace Collatz.Pair

/-- Starting in the lower half of a gap interval, the lower exit has
probability at least one third by the specified deadline. -/
theorem fair_descent_one {lo L t H : ℕ} (hL : 0 < L) (ht : 0 < t)
    (hH : lo + 2 * L ≤ H) (hbudget : 6 * L * (18 * L + 1 + 2 * Nat.log 2 H) ≤ t)
    (s : State) (hs : s.1 ≤ lo + L) :
    1 / 3 ≤ fair (exitStep lo (lo + 2 * L)) t (atMost lo) s := by
  by_cases h : s.1 ≤ lo
  · rw [fair_exit_fixed (by omega)]
    simp [atMost, h]
    norm_num
  let hi := lo + 2 * L
  have hl : lo ≤ s.1 := by omega
  have hu : s.1 < hi := by unfold hi; omega
  apply le_trans _ (fair_exit_lower ht s hl hu)
  have hwidth : (hi : ℝ) - lo = 2 * (L : ℝ) := by
    unfold hi
    push_cast
    ring
  rw [hwidth]
  have hgap : (s.1 : ℝ) - lo ≤ L := by
    have h' : (s.1 : ℝ) ≤ lo + (L : ℝ) := by exact_mod_cast hs
    linarith only [h']
  have hr : (1 : ℝ) / 2 ≤ ((hi : ℝ) - s.1) / (2 * (L : ℝ)) := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [hwidth, hgap]
  have hlog : (Nat.log 2 hi : ℝ) ≤ Nat.log 2 H := by
    exact_mod_cast (Nat.log_mono_right (b := 2) hH)
  have hm : ((s.1 : ℝ) - lo) * (9 * (2 * (L : ℝ)) + 1 + 2 * (Nat.log 2 hi : ℝ)) ≤
      L * (18 * (L : ℝ) + 1 + 2 * (Nat.log 2 H : ℝ)) := by
    apply mul_le_mul hgap _ (by positivity) (by positivity)
    linarith only [hlog]
  have hb : 6 * (L : ℝ) * (18 * (L : ℝ) + 1 + 2 * (Nat.log 2 H : ℝ)) ≤ t :=
    by exact_mod_cast hbudget
  have hp : ((s.1 : ℝ) - lo) * (9 * (2 * (L : ℝ)) + 1 + 2 * (Nat.log 2 hi : ℝ)) / t ≤
      1 / 6 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [hm, hb]
  linarith only [hr, hp]

private theorem alive_bound (n : ℕ) (s : State) : fair step n alive s ≤ 1 := by
  apply fair_le
  intro x
  unfold alive
  split <;> norm_num

/-- Transfer a uniform success estimate at small gaps through a stopped
stage. The hypothesis applies at every time at least N, so an exit at
any earlier step leaves a valid continuation. -/
theorem fair_exit_transfer {lo N R : ℕ} {e p : ℝ} (he : 0 ≤ e)
    (h : ∀ m : ℕ, N ≤ m → ∀ x : State, x.1 ≤ lo →
      fair step m alive x + p ≤ 1 + e * (moment x + R))
    (hi t : ℕ) (s : State) :
    fair step (t + N) alive s + p * fair (exitStep lo hi) t (atMost lo) s ≤
      1 + e * (moment s + (↑(R + t) : ℝ)) := by
  induction t generalizing s with
  | zero =>
    rw [fair_zero, Nat.zero_add, Nat.add_zero]
    by_cases hl : s.1 ≤ lo
    · simpa [atMost, hl] using h N le_rfl s hl
    · rw [atMost, ite_eq_right hl, mul_zero, add_zero]
      exact (alive_bound _ _).trans <| le_add_of_nonneg_right
        (mul_nonneg he (add_nonneg (moment_nonneg _) (by positivity)))
  | succ t ih =>
    by_cases ha : lo < s.1 ∧ s.1 < hi
    · rw [Nat.succ_add, fair_succ, fair_succ, exitStep, exitStep, ite_eq_left ha, ite_eq_left ha]
      have hm : (moment (step s false) + moment (step s true)) / 2 ≤ moment s + 1 :=
        by linarith [moment_step s, moment_nonneg s]
      rw [← Nat.add_assoc, Nat.cast_add, Nat.cast_one]
      linarith only [ih (step s false), ih (step s true), mul_le_mul_of_nonneg_left hm he]
    · rw [fair_exit_fixed ha]
      by_cases hl : s.1 ≤ lo
      · rw [atMost, ite_eq_left hl, mul_one]
        apply (h _ (Nat.le_add_left _ _) s hl).trans
        apply add_le_add_right
        apply mul_le_mul_of_nonneg_left _ he
        rw [Nat.cast_add]
        linarith [show (0 : ℝ) ≤ t.succ by positivity]
      · rw [atMost, ite_eq_right hl, mul_zero, add_zero]
        exact (alive_bound _ _).trans <| le_add_of_nonneg_right
          (mul_nonneg he (add_nonneg (moment_nonneg _) (by positivity)))

/-- A deterministic budget for M descents. The success term loses at
most a factor of three at each boundary. -/
theorem fair_descent {M L t N : ℕ} {e p : ℝ} (he : 0 ≤ e) (hp : 0 ≤ p)
    (hL : 0 < L) (ht : 0 < t)
    (hbudget : 6 * L * (18 * L + 1 + 2 * Nat.log 2 ((M + 1) * L)) ≤ t)
    (hzero : ∀ m : ℕ, N ≤ m → ∀ x : State, x.1 = 0 →
      fair step m alive x + p ≤ 1 + e * moment x) :
    ∀ n : ℕ, M * t + N ≤ n → ∀ s : State, s.1 ≤ M * L →
      fair step n alive s + p * (1 / 3) ^ M ≤
        1 + e * (moment s + (↑(M * t) : ℝ)) := by
  suffices h : ∀ i : ℕ, i ≤ M → ∀ n : ℕ, i * t + N ≤ n → ∀ s : State, s.1 ≤ i * L →
      fair step n alive s + p * (1 / 3) ^ i ≤
        1 + e * (moment s + (↑(i * t) : ℝ)) from h M le_rfl
  intro i
  induction i with
  | zero =>
    intro _ n hn s hs
    simp only [Nat.zero_mul, Nat.zero_add] at hn hs
    simpa using hzero n hn s (Nat.eq_zero_of_le_zero hs)
  | succ i ih =>
    intro hi n hn s hs
    have hi' : i ≤ M := by omega
    have hH : i * L + 2 * L ≤ (M + 1) * L := by
      rw [← Nat.add_mul]
      exact Nat.mul_le_mul_right L (by omega)
    rw [Nat.succ_mul] at hs hn ⊢
    have hexit := fair_descent_one hL ht hH hbudget s hs
    have hn' : i * t + N ≤ n - t := by omega
    have hcont' := fair_exit_transfer (N := n - t) he
      (fun m hm => ih hi' m (hn'.trans hm)) (i * L + 2 * L) t s
    rw [Nat.add_sub_of_le (by omega : t ≤ n)] at hcont'
    rw [pow_succ, ← mul_assoc]
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hexit (by positivity))).trans hcont'

end Collatz.Pair
