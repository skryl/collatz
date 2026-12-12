import Collatz.BarrierPlanRoute

/-!
# Counting short barrier obstructions

The initial octave, rank of failure, elapsed time and reconstruction
error cost at most four polynomial factors in the requested rank.
-/

namespace Collatz.Barrier.Plan

open Finset Collatz.Descent
open scoped Classical

variable (P : Scheme)

private theorem tier_card {R Q q : ℕ} (hR : 10000000 ≤ R) (hq : R < q) (hQ : q ≤ Q)
    {K : ℝ} (hK : 0 < K)
    (hb : ((blocked P q).card : ℝ) ≤ K * (2:ℝ)^q * P.localBase^q) :
    ((tier P R Q q).card : ℝ) ≤
      (Q+1:ℝ) * ((P.budget R+1:ℝ) * (K * (2:ℝ)^Q * P.localBase^R * (32*Q))) := by
  have hs := P.local_pos
  have hi : (tier P R Q q).card ≤ (Icc q Q).card *
      ((range (P.budget R+1)).card * ((blocked P q).card * (16 * q * 2^(Q-(q-1))))) := by
    refine card_biUnion_le_card_mul _ _ _ fun r hr =>
      card_biUnion_le_card_mul _ _ _ fun t _ =>
        card_biUnion_le_card_mul _ _ _ fun v _ => ?_
    obtain ⟨hr,hr'⟩ := mem_Icc.mp hr
    apply (fiber_card (q := q-1) (by omega) (show q-1 ≤ r by omega) t v).trans
    rw [show q-1+1=q by omega]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  rw [card_range] at hi
  apply (Nat.cast_le (α := ℝ) |>.mpr hi).trans
  push_cast
  have hp : (2:ℝ)^q * 2^(Q-(q-1)) = 2^Q * 2 := by
    rw [← pow_add, show q + (Q-(q-1)) = Q+1 by omega, pow_succ]
  have hc : ((Icc q Q).card : ℝ) ≤ Q+1 := by
    exact_mod_cast (show (Icc q Q).card ≤ Q+1 by rw [Nat.card_Icc]; omega)
  refine mul_le_mul hc (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (by positivity) (by positivity)
  apply (mul_le_mul_of_nonneg_right hb (by positivity)).trans
  calc
    _ = K * (2:ℝ)^Q * P.localBase^q * (32*q) := by
      linear_combination K * P.localBase^q * (16*q) * hp
    _ ≤ _ := by
      have h := pow_le_pow_of_le_one P.local_pos.le P.local_le hq.le
      gcongr

/-- A uniform estimate for the reserve below the lifted rank. The
choice of stages establishing it may depend on the final target. -/
def Paced.Local : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ R ≥ 10000000, ∀ Q ≤ P.liftRank R,
    ((lowerBad P R Q).card : ℝ) ≤ K * (R+1:ℝ)^4 * (2:ℝ)^Q * P.localBase^R

theorem lowerBad_card (h : Rate P) :
    ∃ K : ℝ, 0 < K ∧ ∀ R ≥ 10000000, ∀ Q ≤ P.liftRank R,
      ((lowerBad P R Q).card : ℝ) ≤ K * (R+1:ℝ)^4 * (2:ℝ)^Q * P.localBase^R := by
  obtain ⟨K,hK,h⟩ := h
  refine ⟨32768*K,by positivity,?_⟩
  intro R hR Q hQ
  apply (Nat.cast_le (α := ℝ) |>.mpr (card_le_card (lowerBad_subset P hR hQ))).trans
  have hs := P.local_pos
  obtain ⟨_,_,huq,htq⟩ := P.scales R
  unfold spoiled
  apply (Nat.cast_le (α := ℝ) |>.mpr card_biUnion_le).trans
  rw [Nat.cast_sum]
  apply (sum_le_sum (s := Ioc R Q) (fun q hq =>
    tier_card P hR (mem_Ioc.mp hq).1 (mem_Ioc.mp hq).2 hK (h q))).trans
  rw [sum_const, nsmul_eq_mul]
  have hc : ((Ioc R Q).card : ℝ) ≤ 2*(R+1) := by
    exact_mod_cast (show (Ioc R Q).card ≤ 2*(R+1) by rw [Nat.card_Ioc]; omega)
  have hu : (Q+1:ℝ) ≤ 2*(R+1) := by
    exact_mod_cast (show Q+1 ≤ 2*(R+1) by omega)
  calc
    _ ≤ (2*(R+1:ℝ)) * (2*(R+1:ℝ) *
        ((128*(R+1):ℝ) * (K * (2:ℝ)^Q * P.localBase^R * (32*(2*(R+1))))) ) := by
      have hh : (Q:ℝ) ≤ 2*(R+1) := by linarith
      have ht : (P.budget R+1:ℝ) ≤ 128*(R+1) := by
        exact_mod_cast (show P.budget R+1 ≤ 128*(R+1) by omega)
      gcongr
    _ = _ := by ring

end Collatz.Barrier.Plan
