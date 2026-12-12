import Collatz.BarrierPassBudget
import Collatz.BarrierPassFinite

/-!
# Normalization at the early stopping rank
-/

namespace Collatz.Barrier.Fast

open Collatz.Passage Finset
open scoped Classical

private theorem bounded (h : Rate) (d : ℝ) (hd : 1 < d) :
    ∃ K D : ℝ, 0 < K ∧ 0 < D ∧ ∀ R ≥ 10000000, ∀ x N : ℕ, 2^R ≤ N → N ≤ 2^x →
      avg N (loss R ∅ (128*x)) ≤ (1+K*(R+1:ℝ)^4) * (D * (stage R+33:ℝ) *
        d^stage R * (9659067/10000000:ℝ)^stage R) := by
  obtain ⟨K,hK,hf⟩ := Fast.avg_base h
  obtain ⟨a,ha,hbal⟩ := balance d hd
  obtain ⟨E,hE,V₀,hpow⟩ := from_base a ha
  obtain ⟨D,hD,hh⟩ := hbal E hE V₀
  refine ⟨K,D,hK,hD,?_⟩
  intro R hR x N hl hu
  obtain ⟨V,hv,hr,hb⟩ := hh (stage R) ∅
  rw [card_empty, Nat.cast_zero, zero_div, add_zero] at hb
  let J := 1+K*(R+1:ℝ)^4
  have hJ : 1 ≤ J := le_add_of_nonneg_right (by positivity)
  have hj : 0 < J := zero_lt_one.trans_le hJ
  have hu' := hpow V hv R (by omega) (by unfold stage at hr; omega) ∅
    (J * base (2*V) (stage R) ∅) (by unfold base; positivity)
    (fun y hy M hm hm' => by
      apply (hf R hR y M hm hm').trans
      unfold J base
      gcongr) x N hl hu
  apply hu'.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hb hj.le)
  rw [mul_add]
  exact add_le_add le_rfl (le_mul_of_one_le_left (by positivity) hJ)

private theorem spare (r : ℝ) (hr : 96588952/100000000 < r) :
    ∃ d H : ℝ, 1 < d ∧ 0 < H ∧ d^7*(96588952/100000000) = r ∧
      ∀ R : ℕ, (R+1:ℝ) ≤ H*d^R := by
  have hr' : 1 < r / (96588952/100000000) := (one_lt_div (by norm_num)).mpr hr
  let d := (r / (96588952/100000000)) ^ (((7:ℕ):ℝ)⁻¹)
  have hd : 1 < d := Real.one_lt_rpow hr' (by norm_num)
  have hd' := sub_pos.mpr hd
  refine ⟨d,1+1/(d-1),hd,by positivity,?_,?_⟩
  · unfold d
    rw [Real.rpow_inv_natCast_pow (by linarith) (by decide : 7 ≠ 0)]
    exact div_mul_cancel₀ _ (by norm_num)
  intro R
  have h₁ : 1 ≤ d^R := one_le_pow₀ hd.le
  have h₂ : (R:ℝ) ≤ 1 / (d-1) * d^R := by
    have hpow := one_add_mul_le_pow (show -2 ≤ d - 1 by linarith) R
    rw [show 1 + (d-1) = d by ring] at hpow
    rw [div_mul_eq_mul_div, one_mul]
    exact (le_div_iff₀ hd').mpr (by linarith)
  linarith only [h₁,h₂]

theorem bound_avg (h : Rate) (r : ℝ) (hr : 96588952/100000000 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ R ≥ 10000000, ∀ x N : ℕ, 2^R ≤ N → N ≤ 2^x →
      avg N (loss R ∅ (128*x)) ≤ C * r^R := by
  obtain ⟨d,H,hd,hH,he,hs⟩ := spare r hr
  obtain ⟨K,D,hK,hD,hb⟩ := bounded h d hd
  refine ⟨(1+K)*D*33*2*H^5,by positivity,?_⟩
  intro R hR x N hl hu
  apply (hb R hR x N hl hu).trans
  have hd' : 0 < d := by linarith
  have h₁ : (1+K*(R+1:ℝ)^4) ≤ (1+K)*(H*d^R)^4 := by
    rw [add_mul, one_mul]
    have h := hs R
    exact add_le_add (one_le_pow₀ (le_trans (by simp) h)) (by gcongr)
  have h₂ : (stage R+33:ℝ) ≤ 33*(H*d^R) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (hs R) (by norm_num : (0:ℝ) ≤ 33))
    exact_mod_cast (show stage R + 33 ≤ 33*(R+1) by unfold stage; omega)
  have h₃ : d^stage R ≤ (d^R)^2 := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hd.le (by unfold stage; omega)
  have h₄ := stage_compare R
  calc
    _ ≤ (1+K)*(H*d^R)^4 * (D * (33*(H*d^R)) * (d^R)^2 *
        (2 * (96588952/100000000:ℝ)^R)) := by gcongr
    _ = _ := by
      rw [← he, mul_pow (d^7), pow_right_comm d 7 R]
      ring

end Collatz.Barrier.Fast
