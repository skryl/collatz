import Collatz.Pair
import Collatz.Valuation

/-!
# Converting a gap potential to a potential for the pair process

At a positive gap `k`, a move costs one step and the expected number of
holds before that move is bounded by `v k + 1`. If the mean drop of a
function `g` at a move covers all `v k + 2` steps at rate `r k`, the
corrected potential `settle g r` pays that rate on each individual step.
-/

namespace Collatz.Pair

theorem v_real_le (k : ℕ) (hk : 0 < k) : (v k : ℝ) ≤ 3 * (k : ℝ) := by
  have h : v k ≤ 3 * k := by
    have := v_le_log k
    have hlog := Nat.log_le_self 2 k
    omega
  exact_mod_cast h

/-- Subtract the unused allowance for holding time at the current gap.
Clipping at zero keeps the correction nonnegative at every boundary. -/
noncomputable def settle (g r : ℕ → ℝ) (s : State) : ℝ :=
  max 0 (g s.1 - r s.1 * ((v s.1 : ℝ) + 1 - hold s.1 s.2))

theorem settle_nonneg (g r : ℕ → ℝ) (s : State) : 0 ≤ settle g r s := le_max_left _ _

theorem settle_le {g r : ℕ → ℝ} (hg : ∀ i, 0 ≤ g i) (hr : ∀ i, 0 ≤ r i)
    (s : State) : settle g r s ≤ g s.1 := by
  have h : (hold s.1 s.2 : ℝ) ≤ v s.1 + 1 := by exact_mod_cast hold_le s.1 s.2
  exact max_le (hg _) (sub_le_self _ (mul_nonneg (hr _) (sub_nonneg.mpr h)))

/-- The local mean-drop inequality only needs to hold at the current gap.
In particular, neither of the adjacent gaps has to be in the interior. -/
theorem settle_step {g r : ℕ → ℝ} (hg : ∀ i, 0 ≤ g i) (hr : ∀ i, 0 ≤ r i)
    (s : State) (hk : 0 < s.1)
    (hc : (g (s.1 + 1) + g (s.1 - 1)) / 2 + r s.1 * ((v s.1 : ℝ) + 2) ≤ g s.1) :
    (settle g r (step s false) + settle g r (step s true)) / 2 + r s.1 ≤ settle g r s := by
  obtain ⟨k, c⟩ := s
  change 0 < k at hk
  change (g (k + 1) + g (k - 1)) / 2 + r k * ((v k : ℝ) + 2) ≤ g k at hc
  have hval (d : ℤ) : settle g r (k, d) = g k - r k * ((v k : ℝ) + 1 - hold k d) := by
    apply max_eq_right
    have hd : 0 ≤ r k * ((hold k d : ℝ) + 1) :=
      mul_nonneg (hr k) (by positivity)
    linarith only [hc, hg (k + 1), hg (k - 1), hd]
  by_cases he : c % 2 = 0
  · -- Both successors stay at k. The drop in the residual hold pays the step.
    have hd : (hold k (c / 2) : ℝ) + hold k ((3 * c + 1 - (3 : ℤ) ^ k) / 2) + 2 ≤
        2 * (hold k c : ℝ) := by exact_mod_cast hold_sum_add_two_le hk he
    simp only [step, he, ite_true, Bool.false_eq_true, ite_false, hval]
    linarith only [mul_le_mul_of_nonneg_left hd (hr k)]
  · -- The offset is odd. There are no holds left before this move.
    have hu := settle_le hg hr (step (k, c) false)
    have hl := settle_le hg hr (step (k, c) true)
    simp only [step, he, hk.ne', ite_false, Bool.false_eq_true, ite_true] at hu hl ⊢
    rw [hval, hold_odd k he, Nat.cast_zero]
    linarith only [hu, hl, hc]

end Collatz.Pair
