import Collatz.Fair
import Collatz.PairGreen
import Collatz.PairHolding

/-!
# Leaving an interval of count gaps

Stop both paths when their gap first leaves the open interval (lo, hi).
The stopped gap is a martingale. The expected fraction still in the
interval after n bits is at most the initial corrected Green potential
divided by n. Together these give a lower bound for the probability of
reaching the lower boundary by a fixed deadline.
-/

namespace Collatz.Pair

/-- Freeze at either boundary or outside the interval. -/
def exitStep (lo hi : ℕ) (s : State) (b : Bool) : State :=
  if lo < s.1 ∧ s.1 < hi then step s b else s

/-- The indicator of a gap at most lo. -/
noncomputable def atMost (lo : ℕ) (s : State) : ℝ := if s.1 ≤ lo then 1 else 0

/-- The indicator of a gap strictly between the boundaries. -/
noncomputable def inside (lo hi : ℕ) (s : State) : ℝ :=
  if lo < s.1 ∧ s.1 < hi then 1 else 0

theorem fair_exit_fixed {lo hi : ℕ} {s : State} (h : ¬(lo < s.1 ∧ s.1 < hi))
    (n : ℕ) (f : State → ℝ) : fair (exitStep lo hi) n f s = f s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fair_succ]
    simp only [exitStep, h, ite_false] at ih ⊢
    rw [ih]
    ring

/-- Clipping the gap from below at any j ≤ lo preserves the martingale.
In particular j = 0 is the ordinary gap. Taking j = lo avoids a support
condition when comparing with a lower exit indicator. -/
theorem fair_exit_gap {j lo : ℕ} (hj : j ≤ lo) (hi n : ℕ) (s : State) :
    fair (exitStep lo hi) n (fun x => (max j x.1 : ℕ)) s = (max j s.1 : ℕ) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [fair_succ, ih, ih]
    by_cases h : lo < s.1 ∧ s.1 < hi
    · obtain ⟨k, c⟩ := s
      change lo < k ∧ k < hi at h
      have hk : k ≠ 0 := by omega
      have hl : j ≤ k - 1 := by omega
      have hm : j ≤ k := by omega
      have hu : j ≤ k + 1 := by omega
      by_cases hc : c % 2 = 0
      · simp [exitStep, h, step, hc]
      · simp [exitStep, h, step, hc, hk, max_eq_right hl, max_eq_right hm, max_eq_right hu,
          Nat.cast_sub (by omega : 1 ≤ k)]
    · simp only [exitStep, h, ite_false]
      ring

private noncomputable def exitCost (lo hi : ℕ) : State → ℝ :=
  settle (green lo hi) (fun _ => 1)

private theorem exitCost_step {lo hi : ℕ} {s : State} (h : lo < s.1 ∧ s.1 < hi) :
    (exitCost lo hi (step s false) + exitCost lo hi (step s true)) / 2 + 1 ≤
      exitCost lo hi s := by
  apply settle_step (green_nonneg lo hi) (fun _ => zero_le_one) s (by omega)
  simpa using (green_diff h.1 h.2.le).le

private theorem fair_exit_cost_le (lo hi n : ℕ) (s : State) :
    n * fair (exitStep lo hi) n (inside lo hi) s ≤ exitCost lo hi s := by
  induction n generalizing s with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    exact settle_nonneg _ _ _
  | succ n ih =>
    by_cases h : lo < s.1 ∧ s.1 < hi
    · have h₁ : fair (exitStep lo hi) (n + 1) (inside lo hi) s ≤ 1 := by
        apply fair_le
        intro x
        unfold inside
        split <;> norm_num
      rw [Nat.cast_succ, add_mul, one_mul]
      refine (add_le_add le_rfl h₁).trans ?_
      rw [fair_succ, exitStep, exitStep, ite_eq_left h, ite_eq_left h]
      linarith only [ih (step s false), ih (step s true), exitCost_step h]
    · rw [fair_exit_fixed h, inside, ite_eq_right h, mul_zero]
      exact settle_nonneg _ _ _

/-- Deadline penalty for an interval of positive gaps. -/
theorem fair_exit_inside_le (lo hi n : ℕ) (s : State) :
    n * fair (exitStep lo hi) n (inside lo hi) s ≤ green lo hi s.1 :=
  (fair_exit_cost_le lo hi n s).trans
    (settle_le (green_nonneg lo hi) (fun _ => zero_le_one) s)

private theorem gap_floor_le (lo hi : ℕ) (s : State) :
    (hi : ℝ) - ↑(max lo s.1) ≤
      ((hi : ℝ) - lo) * (atMost lo s + inside lo hi s) := by
  by_cases hl : s.1 ≤ lo
  · simp [atMost, inside, hl, not_lt_of_ge hl]
  · have hl' := Nat.lt_of_not_le hl
    rw [max_eq_right hl'.le]
    by_cases hu : s.1 < hi
    · simp [atMost, inside, hl, hl', hu]
      linarith [show (lo : ℝ) ≤ s.1 by exact_mod_cast hl'.le]
    · simp [atMost, inside, hl, hu]
      exact Nat.le_of_not_lt hu

/-- The lower exit probability with the Green potential as the
unnormalized penalty for running out of time. -/
theorem fair_exit_lower_green {lo hi n : ℕ} (hn : 0 < n) (s : State)
    (hl : lo ≤ s.1) (hu : s.1 < hi) :
    ((hi : ℝ) - s.1) / (hi - (lo : ℝ)) - green lo hi s.1 / n ≤
      fair (exitStep lo hi) n (atMost lo) s := by
  have h := lt_of_le_of_lt hl hu
  have hm := fair_mono (exitStep lo hi) n (gap_floor_le lo hi) s
  rw [fair_sub_fun, fair_const, fair_exit_gap le_rfl, max_eq_right hl,
    fair_mul_left, fair_add_fun] at hm
  have hpos : (0 : ℝ) < hi - (lo : ℝ) := sub_pos.mpr (by exact_mod_cast h)
  have hratio := (div_le_iff₀' hpos).mpr hm
  have hpen := (le_div_iff₀' (show (0 : ℝ) < n by positivity)).mpr
    (fair_exit_inside_le lo hi n s)
  linarith only [hratio, hpen]

/-- A lower bound for hitting the lower boundary before the upper one
and within n steps, uniform over the initial offset. -/
theorem fair_exit_lower {lo hi n : ℕ} (hn : 0 < n) (s : State)
    (hl : lo ≤ s.1) (hu : s.1 < hi) :
    ((hi : ℝ) - s.1) / (hi - (lo : ℝ)) -
      ((s.1 : ℝ) - lo) * (9 * ((hi : ℝ) - lo) + 1 + 2 * (Nat.log 2 hi : ℝ)) / n ≤
      fair (exitStep lo hi) n (atMost lo) s := by
  apply le_trans _ (fair_exit_lower_green hn s hl hu)
  apply sub_le_sub_left
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h := hl.trans hu.le
  simpa only [Nat.add_sub_of_le h, Nat.cast_sub h, Nat.cast_sub hl] using
    green_le lo (hi - lo) s.1

end Collatz.Pair
