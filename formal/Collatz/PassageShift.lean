import Collatz.Passage

/-!
# Removing an initial segment before first passage

If n is at least 2^(R+t), every input in the first t shortcut steps is
strictly above the threshold 2^R. The endpoint at time t may attain the
threshold, so the shortened deadline still includes its time zero.
-/

namespace Collatz.Passage

open Finset
open scoped Classical

private theorem rejected_step {R s n : ℕ} {A : Finset ℕ} (hn : 2^R < n) :
    Descent.Rejected R A (s+1) n ↔ Descent.Rejected R A s (shortcut n) := by
  constructor
  · intro h i hi he
    apply h (i+1) (Nat.succ_le_succ hi)
    refine ⟨he.1, ?_⟩
    rintro (_ | j) hj
    · exact hn
    · exact he.2 j (Nat.lt_of_succ_lt_succ hj)
  · rintro h (_ | i) hi he
    · exact (hn.not_ge he.1).elim
    · exact h i (Nat.le_of_succ_le_succ hi) ⟨he.1, fun j hj => he.2 (j+1) (Nat.succ_lt_succ hj)⟩

/-- Shorten the deadline by t and start at the corresponding iterate.
Equality in the size assumption allows a first landing at exactly t. -/
theorem loss_shift (R : ℕ) (A : Finset ℕ) (s t n : ℕ) (hn : 2^(R+t) ≤ n) :
    loss R A (s+t) n = loss R A s (shortcut^[t] n) := by
  induction t generalizing n with
  | zero => rfl
  | succ t ih =>
    rw [← Nat.add_assoc, pow_succ] at hn
    have hm : 2^(R+t) ≤ shortcut n := by
      unfold shortcut
      split <;> omega
    have ht : 2^R < n := by
      have h := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right R t)
      have : 0 < (2:ℕ)^R := by positivity
      omega
    have hn' : 0 < n := (Nat.zero_le _).trans_lt ht
    rw [Function.iterate_succ_apply, ← ih _ hm, ← Nat.add_assoc]
    simp only [loss, hn', shortcut_pos hn', true_and, rejected_step ht]

/-- The cost of shortening the deadline is bounded by the mass of
the initial interval below 2^(R+t) in the half-open sample [0,N). -/
theorem avg_shift (R : ℕ) (A : Finset ℕ) (s t N : ℕ) :
    |avg N (loss R A (s+t)) - avg N (fun n => loss R A s (shortcut^[t] n))| ≤
      2^(R+t) / (N:ℝ) := by
  unfold avg
  rw [← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N), ← sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b := ∑ n ∈ range N, if n < 2^(R+t) then (1:ℝ) else 0)
  · apply sum_le_sum
    intro n _
    by_cases h : n < 2^(R+t)
    · rw [ite_eq_left h, abs_sub_le_iff]
      have h₁ := loss_bound R A (s+t) n
      have h₂ := loss_bound R A s (shortcut^[t] n)
      constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2]
    · rw [ite_eq_right h, loss_shift R A s t n (le_of_not_gt h), sub_self, abs_zero]
  · rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have hsub : (range N).filter (fun n => n < 2^(R+t)) ⊆ range (2^(R+t)) :=
      fun _ hn => mem_range.mpr (mem_filter.mp hn).2
    exact_mod_cast (card_le_card hsub).trans_eq (card_range _)

end Collatz.Passage
