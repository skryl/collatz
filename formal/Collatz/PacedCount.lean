import Collatz.PacedContract

/-!
# Count the defects of the variable slope rule

Keeping the obstruction rank explicit lets the extra slope cost be
paid before the union over ranks.
-/

namespace Collatz.Barrier.Plan.Paced

open Finset Collatz.Descent
open scoped Classical

variable (c : Budget)

private theorem band_card {z : ℝ} (hz : 0 < z) {R Q q : ℕ} (hR : 10000000 ≤ R) (hq : R < q) (hQ : q ≤ Q)
    {K : ℝ} (hK : 0 < K)
    (hb : ((blocked (motion c R) q).card : ℝ) ≤ K * (2:ℝ)^q * z^R) :
    ((band c R Q q).card : ℝ) ≤
      (Q+1:ℝ) * (((c.B:ℝ)*R+1:ℝ) * (K * (2:ℝ)^Q * z^R * (32*Q))) := by
  have hi : (band c R Q q).card ≤ (Icc q Q).card *
      ((range (c.B*R+1)).card * ((blocked (motion c R) q).card * (16 * q * 2^(Q-(q-1))))) := by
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
    _ = K * (2:ℝ)^Q * z^R * (32*q) := by
      linear_combination K * z^R * (16*q) * hp
    _ ≤ _ := by
      gcongr

theorem defects_bound (hcB : c.B ≤ 128) {z : ℝ} (hz : 0 < z) (ht : 2*z^20 ≤ 1) (h : Flexible c.mode z) :
    ∃ K : ℝ, 0 < K ∧ ∀ R ≥ 10000000, ∀ Q ≤ c.floorRank R,
      (((Icc 1 (2^Q)).filter (Descent.Avoids R (c.B*R))).card : ℝ) ≤
        K * (R+1:ℝ)^4 * (2:ℝ)^Q * (c.price z)^R := by
  obtain ⟨K,hK,h⟩ := blocked_variable c h hz ht
  refine ⟨32768*K,by positivity,?_⟩
  intro R hR Q hQ
  apply (Nat.cast_le (α := ℝ) |>.mpr (card_le_card (defects_cover c hR hQ))).trans
  unfold Budget.floorRank at hQ
  have leR : 2*R/c.N ≤ 2*R/30 := Nat.div_le_div_left c.lift.1 (by decide)
  have hp : 0 < c.price z := by unfold Budget.price; positivity
  unfold defects
  apply (Nat.cast_le (α := ℝ) |>.mpr card_biUnion_le).trans
  rw [Nat.cast_sum]
  apply (sum_le_sum (s := Ioc R Q) (fun q hq =>
    band_card c hp hR (mem_Ioc.mp hq).1 (mem_Ioc.mp hq).2 hK (h R hR q (mem_Ioc.mp hq).1 ((mem_Ioc.mp hq).2.trans hQ)))).trans
  rw [sum_const, nsmul_eq_mul]
  have hc : ((Ioc R Q).card : ℝ) ≤ 2*(R+1) := by
    exact_mod_cast (show (Ioc R Q).card ≤ 2*(R+1) by rw [Nat.card_Ioc]; omega)
  have hu : (Q+1:ℝ) ≤ 2*(R+1) := by
    exact_mod_cast (show Q+1 ≤ 2*(R+1) by omega)
  calc
    _ ≤ (2*(R+1:ℝ)) * (2*(R+1:ℝ) *
        ((128*(R+1):ℝ) * (K * (2:ℝ)^Q * (c.price z)^R * (32*(2*(R+1))))) ) := by
      have hh : (Q:ℝ) ≤ 2*(R+1) := by linarith
      have ht : ((c.B:ℝ)*R+1:ℝ) ≤ 128*(R+1) := by
        exact_mod_cast (show c.B*R+1 ≤ 128*(R+1) by have := Nat.mul_le_mul_right R hcB; omega)
      gcongr
    _ = _ := by ring

end Collatz.Barrier.Plan.Paced
