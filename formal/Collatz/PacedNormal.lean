import Collatz.PacedPass
import Collatz.PacedFinite

/-!
# Normalization at the early stopping rank with variable timing
-/

namespace Collatz.Barrier.Plan.Paced

open Collatz.Passage Finset
open scoped Classical

variable (P : Scheme) (U : ℕ)

private theorem bounded (hc : Setup P U) (h : Local P) (d : ℝ) (hd : 1 < d) :
    ∃ K D : ℝ, 0 < K ∧ 0 < D ∧ ∀ R ≥ 10000000, ∀ x N : ℕ, 2^R ≤ N → N ≤ 2^x →
      avg N (loss R ∅ (U*x)) ≤ (1+K*(R+1:ℝ)^4) * (D * (P.stage R+33:ℝ) *
        d^P.stage R * (9659067/10000000:ℝ)^P.stage R) := by
  obtain ⟨K,hK,hf⟩ := avg_base P U hc h
  obtain ⟨a,ha,hbal⟩ := balance d hd
  obtain ⟨E,hE,V₀,hpow⟩ := from_base U hc.clock.lo a ha
  obtain ⟨D,hD,hh⟩ := hbal E hE V₀
  refine ⟨K,D,hK,hD,?_⟩
  intro R hR x N hl hu
  obtain ⟨V,hv,hr,hb⟩ := hh (P.stage R) ∅
  rw [card_empty, Nat.cast_zero, zero_div, add_zero] at hb
  let J := 1+K*(R+1:ℝ)^4
  have hJ : 1 ≤ J := le_add_of_nonneg_right (by positivity)
  have hj : 0 < J := zero_lt_one.trans_le hJ
  have hw := (P.scales R).1
  have hu' := hpow V hv R (by omega) (by omega) ∅
    (J * base (2*V) (P.stage R) ∅) (by unfold base; positivity)
    (fun y hy M hm hm' => by
      apply (hf R hR y M hm hm').trans
      unfold J base
      gcongr) x N hl hu
  apply hu'.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hb hj.le)
  rw [mul_add]
  exact add_le_add le_rfl (le_mul_of_one_le_left (by positivity) hJ)

private theorem spare (r : ℝ) (hr : P.base < r) :
    ∃ d H : ℝ, 1 < d ∧ 0 < H ∧ d^7*(P.base) = r ∧
      ∀ R : ℕ, (R+1:ℝ) ≤ H*d^R := by
  have hbp := P.base_ge
  have hp : 0 < P.base := by linarith
  have hr' : 1 < r / (P.base) := (one_lt_div hp).mpr hr
  let d := (r / (P.base)) ^ (((7:ℕ):ℝ)⁻¹)
  have hd : 1 < d := Real.one_lt_rpow hr' (by norm_num)
  have hd' := sub_pos.mpr hd
  refine ⟨d,1+1/(d-1),hd,by positivity,?_,?_⟩
  · unfold d
    rw [Real.rpow_inv_natCast_pow (by linarith) (by decide : 7 ≠ 0)]
    exact div_mul_cancel₀ _ hp.ne'
  intro R
  have h₁ : 1 ≤ d^R := one_le_pow₀ hd.le
  have h₂ : (R:ℝ) ≤ 1 / (d-1) * d^R := by
    have hpow := one_add_mul_le_pow (show -2 ≤ d - 1 by linarith) R
    rw [show 1 + (d-1) = d by ring] at hpow
    rw [div_mul_eq_mul_div, one_mul]
    exact (le_div_iff₀ hd').mpr (by linarith)
  linarith only [h₁,h₂]

theorem bound_avg (hc : Setup P U) (h : Local P) (r : ℝ) (hr : P.base < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ R ≥ 10000000, ∀ x N : ℕ, 2^R ≤ N → N ≤ 2^x →
      avg N (loss R ∅ (U*x)) ≤ C * r^R := by
  obtain ⟨d,H,hd,hH,he,hs⟩ := spare P r hr
  obtain ⟨K,D,hK,hD,hb⟩ := bounded P U hc h d hd
  refine ⟨(1+K)*D*33*2*H^5,by positivity,?_⟩
  intro R hR x N hl hu
  apply (hb R hR x N hl hu).trans
  obtain ⟨_,hu,hv,_⟩ := P.scales R
  have hb' := P.base_ge
  have hp : 0 < P.base := by linarith
  have hd' : 0 < d := by linarith
  have h₁ : (1+K*(R+1:ℝ)^4) ≤ (1+K)*(H*d^R)^4 := by
    rw [add_mul, one_mul]
    have h := hs R
    exact add_le_add (one_le_pow₀ (le_trans (by simp) h)) (by gcongr)
  have h₂ : (P.stage R+33:ℝ) ≤ 33*(H*d^R) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (hs R) (by norm_num : (0:ℝ) ≤ 33))
    exact_mod_cast (show P.stage R + 33 ≤ 33*(R+1) by omega)
  have h₃ : d^P.stage R ≤ (d^R)^2 := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hd.le (by omega)
  have h₄ := hc.shift R
  calc
    _ ≤ (1+K)*(H*d^R)^4 * (D * (33*(H*d^R)) * (d^R)^2 *
        (2 * (P.base:ℝ)^R)) := by gcongr
    _ = _ := by
      rw [← he, mul_pow (d^7), pow_right_comm d 7 R]
      ring

private theorem small_rank {R L : ℕ} (h : R ≤ L) (X : ℕ)
    {r : ℝ} (hr : P.base < r) :
    (((Icc 1 X).filter (Descent.Avoids R (U*(X.log2+1)))).card:ℝ) ≤
      2^L * X * r^R := by
  have hp := P.base_ge
  have hl : (1/2:ℝ)^L ≤ r^R :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) h).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith) _)
  apply (Nat.cast_le (α := ℝ) |>.mpr ((card_filter_le _ _).trans
    (show (Icc 1 X).card ≤ X by simp))).trans
  calc
    (X:ℝ) = 2^L * X * (1/2:ℝ)^L := by
      rw [mul_right_comm, ← mul_pow, show (2:ℝ)*(1/2)=1 by norm_num, one_pow, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)

theorem uniform_avoidance (hc : Setup P U) (h : Local P) (r : ℝ) (hr : P.base < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ R X : ℕ,
      (((Icc 1 X).filter (Descent.Avoids R (U*(X.log2+1)))).card:ℝ) ≤
        K * X * r^R := by
  have hp := P.base_ge
  obtain ⟨C,hC,hb⟩ := bound_avg P U hc h r hr
  have hr' : 0 < r := by linarith
  let L : ℕ := 10000000
  have hL : (0:ℝ) < 2^L := by positivity
  refine ⟨2*C+2^L,by positivity,?_⟩
  intro R X
  by_cases hR : L ≤ R
  · by_cases hX : 2^R ≤ X
    · have hpos : 0 < X := (Nat.two_pow_pos R).trans_le hX
      have hx : X+1 ≤ 2^(X.log2+1) :=
        (Nat.log2_lt hpos.ne').mp (Nat.lt_succ_self X.log2)
      have he : Descent.Rejected R ∅ (U*(X.log2+1)) = Descent.Avoids R (U*(X.log2+1)) := by
        funext n
        simp only [Descent.rejected_iff, notMem_empty, and_false, exists_false, or_false]
      rw [← he,avg_card]
      apply (mul_le_mul_of_nonneg_left (hb R hR _ _ (hX.trans (Nat.le_succ X)) hx)
        (by positivity : 0 ≤ (X:ℝ)+1)).trans
      have hx' : (X+1:ℝ) ≤ 2*X := by exact_mod_cast (show X+1 ≤ 2*X by omega)
      calc
        _ ≤ (2*X:ℝ) * (C * r^R) := mul_le_mul_of_nonneg_right hx' (by positivity)
        _ = 2*C*X*r^R := by ring
        _ ≤ _ := by gcongr; exact le_add_of_nonneg_right hL.le
    · have he : ((Icc 1 X).filter (Descent.Avoids R (U*(X.log2+1)))) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro n hn
        have hu := (mem_Icc.mp (mem_filter.mp hn).1).2
        have hz : 2^R < n := (mem_filter.mp hn).2 0 (Nat.zero_le _)
        omega
      rw [he, card_empty, Nat.cast_zero]
      positivity
  · apply (small_rank P U (le_of_not_ge hR) X hr).trans
    gcongr
    exact le_add_of_nonneg_left (by positivity)

end Collatz.Barrier.Plan.Paced
