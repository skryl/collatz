import Collatz.DescentFiber
import Collatz.DescentParity
import Collatz.DescentRoute
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Summing the first-passage count

The time of entry costs one factor of the starting rank. The
reconstruction error at rank q costs only a factor of q + 1.
-/

namespace Collatz.Descent

open Finset

theorem atRank_card {r q : ℕ} (hq : 8 ≤ q) (hr : q ≤ r) :
    ((atRank r q).card : ℝ) ≤
      (128*r+1 : ℝ) * 32 * 2^r * ((q+1 : ℝ) * (969/1000 : ℝ)^q) := by
  have hi : (atRank r q).card ≤ (range (128*r+1)).card *
      ((badRank q).card * (16 * (q+1) * 2^(r-q))) :=
    card_biUnion_le_card_mul _ _ _ fun t _ =>
      card_biUnion_le_card_mul _ _ _ fun v _ => fiber_card hq hr t v
  rw [card_range] at hi
  apply (Nat.cast_le (α := ℝ) |>.mpr hi).trans
  push_cast
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (badRank_card q) (by positivity)) (by positivity)).trans
  have hp : (2:ℝ)^q * 2^(r-q) = 2^r := by rw [← pow_add, Nat.add_sub_of_le hr]
  rw [← hp]
  exact le_of_eq (by ring)

private theorem sum_step {R r : ℕ} (h : R ≤ r) :
    Icc R r = insert R (Icc (R+1) r) := by
  ext x
  simp only [mem_Icc, mem_insert]
  omega

private theorem sum_bound (R r : ℕ) :
    (∑ q ∈ Icc R r, (q+1 : ℝ)*(969/1000 : ℝ)^q) ≤
      33 * (R+33 : ℝ) * (969/1000 : ℝ)^R := by
  suffices hh : ∀ k R : ℕ, r < R + k →
      (∑ q ∈ Icc R r, (q+1 : ℝ)*(969/1000 : ℝ)^q) ≤
        33 * (R+33 : ℝ) * (969/1000 : ℝ)^R from hh (r+1) R (by omega)
  intro k
  induction k with
  | zero =>
    intro b h
    rw [Icc_eq_empty_of_lt (show r < b by omega), sum_empty]
    positivity
  | succ k ih =>
    intro b h
    by_cases hb : b ≤ r
    · rw [sum_step hb, sum_insert (by simp)]
      apply (add_le_add_right (ih (b+1) (by omega)) _).trans
      push_cast
      rw [pow_succ]
      have hp : 0 ≤ (969/1000 : ℝ)^b := by positivity
      linarith only [hp, mul_nonneg (Nat.cast_nonneg (α := ℝ) b) hp]
    · rw [Icc_eq_empty_of_lt (show r < b by omega), sum_empty]
      positivity

theorem cover_card {R : ℕ} (hR : 8 ≤ R) (r : ℕ) :
    ((cover r R).card : ℝ) ≤
      (128*r+1 : ℝ) * 32 * 2^r * (33 * (R+33 : ℝ) * (969/1000 : ℝ)^R) := by
  unfold cover
  apply (Nat.cast_le (α := ℝ) |>.mpr card_biUnion_le).trans
  rw [Nat.cast_sum]
  apply le_trans _ (mul_le_mul_of_nonneg_left (sum_bound R r) (by positivity))
  rw [mul_sum]
  exact sum_le_sum fun q hq => atRank_card (hR.trans (mem_Icc.mp hq).1) (mem_Icc.mp hq).2

end Collatz.Descent
