import Collatz.BarrierPlanHit

/-!
# A uniform first-landing estimate with both deadlines
-/

namespace Collatz.Barrier.Plan

open Finset Collatz.Descent Collatz.Mean
open scoped Classical

variable (P : Scheme)

/-- The clock affects only the avoidance term. -/
theorem landing_of_avoidance_local (hsu : Suitable P) (h : Paced.Local P) {v : ℝ} (hv : P.localBase ≤ v)
    (t : ℕ → ℕ) (avoid : ∀ r : ℝ, v < r → ∃ K : ℝ, 0 < K ∧ ∀ R X : ℕ,
      (((Icc 1 X).filter (Descent.Avoids R (t X))).card : ℝ) ≤ K * X * r^R)
    (c : ℝ) (hc : 1 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℕ, ∀ X ≥ 2^R, ∀ A : Finset ℕ,
      (((Icc 1 X).filter (Rejected R A (t X))).card : ℝ) ≤
        K * X * c^R * (v^R + A.card / (2:ℝ)^R) := by
  have hv' : 0 < v := P.local_pos.trans_le hv
  have hc' : 0 < c := by linarith
  obtain ⟨K,hK,hp⟩ := uniform_prior_local P hsu h c hc
  obtain ⟨D,hD,he⟩ := avoid (c*v) (lt_mul_of_one_lt_left hv' hc)
  refine ⟨K+D,by positivity,?_⟩
  intro R X hX A
  have hs : (Icc 1 X).filter (Rejected R A (t X)) ⊆
      (Icc 1 X).filter (BadLanding R A) ∪ (Icc 1 X).filter (Descent.Avoids R (t X)) := by
    intro n hn
    obtain ⟨hn,hm⟩ := mem_filter.mp hn
    rcases rejected_iff.mp hm with h | ⟨i,_,hi,ha⟩
    · exact mem_union_right _ (mem_filter.mpr ⟨hn,h⟩)
    refine mem_union_left _ (mem_filter.mpr ⟨hn, fun j hj => ?_⟩)
    have eq : i = j := le_antisymm (le_of_not_gt fun h => (hi.2 j h).not_ge hj.1)
      (le_of_not_gt fun h => (hj.2 i h).not_ge hi.1)
    exact eq ▸ ha
  apply (Nat.cast_le (α := ℝ) |>.mpr ((card_le_card hs).trans (card_union_le _ _))).trans
  rw [Nat.cast_add]
  apply (add_le_add (hp R X hX A) (he R X)).trans
  rw [add_mul K,add_mul (K*X),add_mul (K*X*c^R),mul_pow]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left
      (add_le_add (pow_le_pow_left₀ P.local_pos.le hv R) le_rfl) (by positivity)
  · rw [← mul_assoc (D*X)]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)

theorem landing_of_avoidance (hsu : Suitable P) (h : Rate P) {v : ℝ} (hv : P.localBase ≤ v)
    (t : ℕ → ℕ) (avoid : ∀ r : ℝ, v < r → ∃ K : ℝ, 0 < K ∧ ∀ R X : ℕ,
      (((Icc 1 X).filter (Descent.Avoids R (t X))).card : ℝ) ≤ K * X * r^R)
    (c : ℝ) (hc : 1 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℕ, ∀ X ≥ 2^R, ∀ A : Finset ℕ,
      (((Icc 1 X).filter (Rejected R A (t X))).card : ℝ) ≤
        K * X * c^R * (v^R + A.card / (2:ℝ)^R) :=
  landing_of_avoidance_local P hsu (lowerBad_card P h) hv t avoid c hc

end Collatz.Barrier.Plan
