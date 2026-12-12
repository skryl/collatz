import Collatz.Counts

/-!
# From a predecessor estimate to positive lower density

Separate the finite inclusion and the rounding argument from the large
external proof. The hypothesis here is a finite-count inequality for one
target. Density.lean supplies it from the pinned implementation.
-/

namespace Collatz

open Finset
open scoped Classical

def ReachesTarget (t n : ℕ) : Prop := ∃ k, collatz^[k] n = t

/-- An odd predecessor is positive and has a visit to the specified target. -/
theorem odd_predecessor_bound (t X : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (h : ∀ n, P n → Odd n ∧ ReachesTarget t n) :
    #{n ∈ range X | P n} ≤ count (ReachesTarget t) X := by
  apply card_le_card
  intro n hn
  obtain ⟨hnX, hp⟩ := mem_filter.mp hn
  obtain ⟨⟨k, hk⟩, hr⟩ := h n hp
  have := mem_range.mp hnX
  exact mem_anchors.mpr ⟨by omega, by omega, hr⟩

/-- The power tower stays symbolic. This works for any natural exponent. -/
private theorem density_denominator_pos {t : ℕ} (ht : 0 < t) (a : ℕ) :
    0 < 1 / ((t : ℝ) ^ (25 / 11 : ℝ) * 2 ^ a) := by
  exact one_div_pos.mpr (mul_pos (Real.rpow_pos_of_pos (by exact_mod_cast ht) _)
    (pow_pos (by norm_num) _))

theorem density_constant_pos {t : ℕ} (ht : 0 < t) : 0 < collatzDensityDep t :=
  density_denominator_pos ht _

theorem fails_of_reaches_target {t n : ℕ} (ht : Fails t) (hn : ReachesTarget t n) :
    Fails n := by
  obtain ⟨k, hk⟩ := hn
  intro hr
  apply ht
  rw [← hk]
  clear hk
  induction k with
  | zero => exact hr
  | succ k ih => rw [Function.iterate_succ_apply', reaches_collatz]; exact ih

theorem density_mono {P Q : ℕ → Prop} (h : PositiveLowerDensity P)
    (hpq : ∀ n, P n → Q n) : PositiveLowerDensity Q := by
  obtain ⟨d, N, hd, hh⟩ := h
  exact ⟨d, N, hd, fun X hX => (hh X hX).trans (Nat.mul_le_mul_left d
    (count_mono fun n _ _ => hpq n))⟩

end Collatz
