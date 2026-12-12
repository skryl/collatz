import Collatz.HarmonicBase
import Collatz.BranchComponents

/-!
# Replacing a time average by its component representative

The difference between time averages at two positions a bounded
number of steps apart tends to zero. Only the finitely many starts
at a fixed harmonic boundary are needed simultaneously.
-/

namespace Collatz.Harmonic

open Finset Filter Topology

/-- A common value on each orbit component, at every finite time. -/
noncomputable def rep (m n : ℕ) : ℝ := f m (Branch.least n)

theorem rep_bound (m n : ℕ) : |rep m n| ≤ 1 :=
  f_bound m (Branch.least n)

theorem rep_step (m n : ℕ) : rep m (shortcut n) = rep m n := by
  rw [rep, Branch.least_shortcut, rep]

private theorem shift_shortcut (n : ℕ) :
    Tendsto (fun m => f m n - f m (shortcut n)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_natCast_atTop_atTop.const_div_atTop (2:ℝ))
  refine Eventually.of_forall fun m => ?_
  rw [Real.norm_eq_abs, f, f, ← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg m)
  have ha := Bias.lipschitz_le (Nat.le_add_left m 1) n
  rw [Bias.excess_add, Function.iterate_one, Nat.cast_add, Nat.cast_one, abs_le] at ha
  have hb := Bias.mag 1 n
  rw [Nat.cast_one, abs_le] at hb
  rw [abs_le]
  constructor <;> linarith only [ha.1, ha.2, hb.1, hb.2]

private theorem shift_collatz (n : ℕ) :
    Tendsto (fun m => f m n - f m (collatz n)) atTop (𝓝 0) := by
  by_cases he : n%2 = 0
  · rw [show collatz n = shortcut n by simp [collatz, shortcut, he]]
    exact shift_shortcut n
  have h : shortcut (collatz n) = shortcut n := by
    have ht : (3 * n + 1) % 2 = 0 := by omega
    rw [shortcut_eq_two_steps he]
    simp [shortcut, collatz, ht, he]
  have ht := (shift_shortcut n).sub (shift_shortcut (collatz n))
  simpa only [h, sub_sub_sub_cancel_right, sub_zero] using ht

private theorem shift_iter (n k : ℕ) :
    Tendsto (fun m => f m n - f m (collatz^[k] n)) atTop (𝓝 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simpa only [sub_add_sub_cancel, add_zero, Function.iterate_succ_apply'] using
      ih.add (shift_collatz (collatz^[k] n))

theorem swap (n : ℕ) : Tendsto (fun m => f m n - rep m n) atTop (𝓝 0) := by
  obtain ⟨i,k,he⟩ := Branch.least_join n
  have ht := (shift_iter n i).sub (shift_iter (Branch.least n) k)
  simpa only [he, sub_sub_sub_cancel_right, sub_zero, rep] using ht

private theorem swap_J (A B : ℕ) :
    Tendsto (fun m => J (f m) A B - J (rep m) A B) atTop (𝓝 0) := by
  have ht := tendsto_finsetSum (Ico A B) (fun n _ => (swap n).div_const (n:ℝ))
  simpa only [J, sub_div, zero_div, sum_const_zero, sum_sub_distrib] using ht

theorem swap_L (A : ℕ) :
    Tendsto (fun m => L (f m) A - L (rep m) A) atTop (𝓝 0) := by
  have ht := (swap_J A (2*A)).sub ((swap_J A (3*A)).div_const 2)
  rw [zero_div, sub_zero] at ht
  refine ht.congr' (Eventually.of_forall fun m => ?_)
  unfold L
  ring

end Collatz.Harmonic
