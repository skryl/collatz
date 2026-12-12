import Collatz.StrongEmpiricalLimit

/-!
# Summing empirical powers over a new layer
-/

namespace Collatz.Barrier.Empirical

open Finset Filter Topology
open scoped Classical

private theorem scalar {x p : ℝ} (hx : 0 ≤ x) (hp : 0 < p) (hp' : p ≤ 1) (R : ℕ) :
    x^p ≤ ((2:ℝ)^(1-p))^R * (x + 1/2^R) := by
  let y : ℝ := x + 1/2^R
  have hy : 0 < y := by unfold y; positivity
  have hm : y⁻¹ ≤ (2:ℝ)^R := by
    apply (inv_le_comm₀ hy (by positivity)).mpr
    unfold y
    rw [← one_div]
    exact le_add_of_nonneg_left hx
  have hq : y^p = (y⁻¹)^(1-p) * y := by
    rw [← Real.rpow_neg_eq_inv_rpow, neg_sub, Real.rpow_sub hy, Real.rpow_one]
    field_simp
  apply (Real.rpow_le_rpow hx (le_add_of_nonneg_right (by positivity : (0:ℝ) ≤ 1/2^R)) hp.le).trans
  change y^p ≤ _ * y
  rw [hq]
  apply mul_le_mul_of_nonneg_right _ hy.le
  apply (Real.rpow_le_rpow (by positivity) hm (sub_nonneg.mpr hp')).trans_eq
  rw [← Real.rpow_natCast_mul (by norm_num),mul_comm,Real.rpow_mul_natCast (by norm_num)]

theorem power_limit {S : ℕ → Finset ℕ} {u : ℕ → ℕ → ℝ} {a : ℕ → ℝ}
    {p r C K : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (hr : 0 < r)
    (hρ : r * 2^(1-p) < 1)
    (hu : ∀ N i, 0 ≤ u N i)
    (hc : ∀ N q i, i ∉ S (q+N) → u N i = 0)
    (hl : ∀ i, Tendsto (fun N => u N i) atTop (𝓝 (a i)))
    (ha : Summable fun i => (a i)^p)
    (hm : Monotone S)
    (hC : 0 < C) (hs : ∀ R, ((S R).card:ℝ) ≤ C * (2*r)^R)
    (hK : 0 < K)
    (ht : ∀ N : ℕ, ∀ R ≥ 8, (∑ i ∈ S (R+1) \ S R, u N i) ≤ K*r^R) :
    Tendsto (fun N => ∑' i, (u N i)^p) atTop (𝓝 (∑' i, (a i)^p)) := by
  refine limit_of_steps (S := S) (fun N i => Real.rpow_nonneg (hu N i) _)
    (fun N q i hi => by rw [hc N q i hi, Real.zero_rpow hp.ne'])
    (fun i => (hl i).rpow_const (.inr hp.le)) ha (by positivity) hρ
    (show 0 < K+C*(2*r) by positivity) ?_
  intro N R hR
  rw [← sum_sdiff (show S R ⊆ S (R+1) from hm (Nat.le_succ _)), add_comm]
  apply add_le_add le_rfl
  apply (sum_le_sum (fun i _ => scalar (hu N i) hp hp' R)).trans
  rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul]
  have hw := (Nat.cast_le (α := ℝ) |>.mpr
    (card_le_card (sdiff_subset (s := S (R+1)) (t := S R)))).trans (hs _)
  apply (mul_le_mul_of_nonneg_left (add_le_add (ht N R hR)
    (mul_le_mul_of_nonneg_right hw (by positivity))) (by positivity)).trans_eq
  rw [pow_succ,mul_pow (2:ℝ),mul_pow r]
  field_simp

end Collatz.Barrier.Empirical
