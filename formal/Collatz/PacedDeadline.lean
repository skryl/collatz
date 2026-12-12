import Collatz.PacedNormal
import Collatz.Deadline

/-!
# Ordinary clocks from the adaptive descent

For a nonincreasing shortcut prefix, the odd count costs at most
53 ordinary steps per 84 shortcuts, since `2^84 ≤ 3^53`.
-/

namespace Collatz.Barrier.Plan.Paced

open Finset
open scoped Classical

/-- A start still above the target after the ordinary-time allowance. -/
noncomputable def stalled (U B X : ℕ) : Finset ℕ :=
  (Icc 1 X).filter fun n => ∀ j, 84*j ≤ 137*(U*(X.log2+1)) → B < collatz^[j] n

private theorem odd_cost {n i : ℕ} (hn : 0 < n) (hi : shortcut^[i] n ≤ n) :
    84 * oddInputs i n ≤ 53 * i := by
  have h : 3^(oddInputs i n) ≤ 2^i := by
    exact Nat.le_of_mul_le_mul_right ((Digit.homogeneous_le i n).trans
      (Nat.mul_le_mul_left _ hi)) hn
  have hp : 2^(84 * oddInputs i n) ≤ 2^(53*i) := by
    rw [pow_mul, mul_comm 53, pow_mul]
    apply (Nat.pow_le_pow_left (by decide : 2^84 ≤ 3^53) _).trans
    rw [← pow_mul, mul_comm, pow_mul]
    exact Nat.pow_le_pow_left h _
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hp

private theorem barrier_time {n B i L : ℕ} (hn : 0 < n)
    (ht : i ≤ L) (hi : shortcut^[i] n ≤ B) :
    ∃ j, 84*j ≤ 137*L ∧ collatz^[j] n ≤ B := by
  by_cases h : n ≤ B
  · exact ⟨0, by omega, h⟩
  have hq := odd_cost hn (hi.trans (Nat.le_of_not_ge h))
  exact ⟨i + oddInputs i n, by omega, by rw [Deadline.exact_time]; exact hi⟩

variable (P : Scheme) (U : ℕ)

private theorem fast_subset {B X R : ℕ} (hb : 2^R ≤ B) :
    stalled U B X ⊆ (Icc 1 X).filter (Descent.Avoids R (U*(X.log2+1))) := by
  intro n hn
  obtain ⟨hx,hs⟩ := mem_filter.mp hn
  refine mem_filter.mpr ⟨hx, fun i hi => ?_⟩
  by_contra! h
  obtain ⟨j,hj,he⟩ := barrier_time (mem_Icc.mp hx).1 hi (h.trans hb)
  exact (hs j hj).not_ge he

theorem barrier_power (hc : Setup P U) (h : Local P) (a : ℝ) (ha : 0 < a)
    (hr : (P.base:ℝ) * (2:ℝ)^a < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ B > 0, ∀ X : ℕ, (stalled U B X).card * (B:ℝ)^a ≤ K * X := by
  let u := (2:ℝ)^a
  have hu : 0 < u := by unfold u; positivity
  obtain ⟨C,hC,h⟩ := uniform_avoidance P U hc h (1/u) ((lt_div_iff₀ hu).mpr hr)
  refine ⟨C*u, by positivity, ?_⟩
  intro B hB X
  let R := B.log2
  have h₁ := (Nat.cast_le (α := ℝ) |>.mpr
    (card_le_card (fast_subset U (X := X) (Nat.log2_self_le hB.ne')))).trans (h R X)
  have h₂ : (B:ℝ)^a ≤ u^(R+1) := by
    have hb : (B:ℝ) ≤ 2^(R+1) := by
      exact_mod_cast ((Nat.log2_lt hB.ne').mp (Nat.lt_succ_self R)).le
    apply (Real.rpow_le_rpow (Nat.cast_nonneg B) hb ha.le).trans_eq
    unfold u
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
      Real.rpow_mul (by norm_num), Real.rpow_natCast]
  apply (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans_eq
  rw [div_pow, one_pow, pow_succ]
  field_simp

end Collatz.Barrier.Plan.Paced
