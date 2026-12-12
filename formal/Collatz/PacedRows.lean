import Collatz.PacedRapid
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Trading a small amount of exponent for an earlier deadline

For each calibrated schedule with extra rank allowance `R / w`,
the power of the target drops by at most `1 / w`. The original
clock corresponds to `w = 0` using division by zero in Lean.
-/

namespace Collatz.Barrier.Plan.Paced

open Finset
open scoped Classical

private theorem upper_price {v : ℝ} (hv : v ≤ 964898/1000000) (c : Budget) (hw : 750 ≤ c.w) :
    c.price v ≤ 9659067/10000000 := by
  have hp : (0:ℝ) < c.w := by exact_mod_cast (show 0 < c.w by omega)
  have hl : (750:ℝ) ≤ c.w := by exact_mod_cast hw
  have h : (2:ℝ)^(1/(c.w:ℝ)) ≤ 100093/100000 := by
    apply (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (show 1/(c.w:ℝ) ≤ 1/750 by gcongr)).trans
    apply le_of_pow_le_pow_left₀ (by decide : 750 ≠ 0) (by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show (1/750:ℝ) * (750:ℕ) = 1 by norm_num, Real.rpow_one]
    have h₁ : (10718/10000:ℝ) ≤ (100093/100000:ℝ)^75 := by norm_num
    apply le_trans (b := (10718/10000:ℝ)^10) (by norm_num)
    rw [show 750 = 75*10 by decide, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) h₁ _
  unfold Budget.price
  exact (mul_le_mul hv h (by positivity) (by norm_num)).trans (by norm_num)

private theorem lower_price {v : ℝ} (hv : 0 < v) (c : Budget) (hw : 500 ≤ c.w) :
    v * (1 + 693/1000/c.w) ≤ c.price v := by
  unfold Budget.price
  apply mul_le_mul_of_nonneg_left _ hv.le
  rw [Real.rpow_def_of_pos (by norm_num)]
  have hp : (0:ℝ) < c.w := by exact_mod_cast (show 0 < c.w by omega)
  have he := Real.add_one_le_exp (Real.log 2 * (1/(c.w:ℝ)))
  have hl : 693/1000 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  rw [mul_one_div] at he ⊢
  apply le_trans _ he
  rw [add_comm]
  exact add_le_add_left (div_le_div_of_nonneg_right hl hp.le) _

private theorem six_upper {v : ℝ} (hv : v ≤ 963903/1000000) (c : Budget) (hw : 500 ≤ c.w) :
    c.price v ≤ 9659067/10000000 := by
  have hl : (500:ℝ) ≤ c.w := by exact_mod_cast hw
  have h : (2:ℝ)^(1/(c.w:ℝ)) ≤ 10014/10000 := by
    apply (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (show 1/(c.w:ℝ) ≤ 1/500 by gcongr)).trans
    apply le_of_pow_le_pow_left₀ (by decide : 500 ≠ 0) (by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show (1/500:ℝ) * (500:ℕ) = 1 by norm_num, Real.rpow_one]
    have h₁ : (10724/10000:ℝ) ≤ (10014/10000:ℝ)^50 := by norm_num
    apply le_trans (b := (10724/10000:ℝ)^10) (by norm_num)
    rw [show 500 = 50*10 by decide, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) h₁ _
  unfold Budget.price
  exact (mul_le_mul hv h (by positivity) (by norm_num)).trans (by norm_num)

theorem calibrated_row {u : Mode} {v α : ℝ} (h : Flexible u v)
    (hv : 1/2 < v) (hv' : v ≤ 964898/1000000) (hg : v * (2:ℝ)^α < 1)
    (w N b B V j C : ℕ) (a : ℝ)
    (bounds : 750 ≤ w ∧ 30 ≤ N ∧ 30*w + 320*N ≤ w*N ∧ 2 ≤ B ∧ 33 ≤ C ∧ C ≤ 128 ∧ B+9 ≤ C ∧ N ≤ 2*V)
    (start : ∀ R ≥ 10000000, (u.pace-1)^b*(2*R/N+reserve u w R) ≤ u.pace^b*reserve u w R)
    (time : ∀ R ≥ 10000000, ∀ Q ≤ R+2*R/N, u.cost b R Q Q ≤ B*R)
    (hl : (9659067/10000000:ℝ)^(V+1) ≤ (v * (1+693/1000/(w:ℝ)))^V)
    (ht : let A := (V+1)*N
          let E := 2*V-N
          (C-10)*E*10^j ≤ 10*A*9^j ∧
          9*A*9^j ≤ (C-10)*E*10^j ∧
          ((j+1)*A+B*(V*N))*9^j ≤ C*A*9^j + (C-10)*E*10^j)
    (ha : 0 < a ∧ a + 1/(w:ℝ) ≤ α) :
    ∃ K : ℝ, 0 < K ∧ ∀ B > 0, ∀ X : ℕ,
      (stalled C B X).card * (B:ℝ)^a ≤ K * X := by
  obtain ⟨hw, hn, hn', hb, h₁, h₂, h₃, h₄⟩ := bounds
  let c : Budget := ⟨u,w,N,b,B,Or.inl (by omega),⟨by omega,Or.inr ⟨hn,Or.inr hn'⟩⟩,hb,start,time⟩
  have h₀ : 500 ≤ c.w := by change 500 ≤ w; omega
  have hp : 0 < v := lt_trans (by norm_num) hv
  let s : Cadence v :=
    ⟨c,V,C,h₁,h₂,h₃,h₄,hv,upper_price hv' c hw,
      hl.trans (pow_le_pow_left₀ (by positivity) (lower_price hp c h₀) _),j,ht⟩
  apply s.ordinary h a ha.1
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) ha.2) hp.le) hg

theorem six_row {u : Mode} {v α : ℝ} (h : Flexible u v)
    (hv : 1/2 < v) (hv' : v ≤ 963903/1000000) (hg : v * (2:ℝ)^α < 1)
    (w N b B V j C : ℕ) (a : ℝ)
    (bounds : 500 ≤ w ∧ 23 ≤ N ∧ 344*w + 3740*N ≤ 15*w*N ∧ u.width = 5030 ∧ 2 ≤ B ∧ 33 ≤ C ∧ C ≤ 128 ∧ B+9 ≤ C ∧ N ≤ 2*V)
    (start : ∀ R ≥ 10000000, (u.pace-1)^b*(2*R/N+reserve u w R) ≤ u.pace^b*reserve u w R)
    (time : ∀ R ≥ 10000000, ∀ Q ≤ R+2*R/N, u.cost b R Q Q ≤ B*R)
    (hl : (9659067/10000000:ℝ)^(V+1) ≤ (v * (1+693/1000/(w:ℝ)))^V)
    (ht : let A := (V+1)*N
          let E := 2*V-N
          (C-10)*E*10^j ≤ 10*A*9^j ∧
          9*A*9^j ≤ (C-10)*E*10^j ∧
          ((j+1)*A+B*(V*N))*9^j ≤ C*A*9^j + (C-10)*E*10^j)
    (ha : 0 < a ∧ a + 1/(w:ℝ) ≤ α) :
    ∃ K : ℝ, 0 < K ∧ ∀ B > 0, ∀ X : ℕ,
      (stalled C B X).card * (B:ℝ)^a ≤ K * X := by
  obtain ⟨hw, hn, hn', hm, hb, h₁, h₂, h₃, h₄⟩ := bounds
  let c : Budget := ⟨u,w,N,b,B,Or.inl hw,⟨hn,Or.inl ⟨hm,Or.inr hn'⟩⟩,hb,start,time⟩
  have hp : 0 < v := lt_trans (by norm_num) hv
  let s : Cadence v :=
    ⟨c,V,C,h₁,h₂,h₃,h₄,hv,six_upper hv' c hw,
      hl.trans (pow_le_pow_left₀ (by positivity) (lower_price hp c hw) _),j,ht⟩
  apply s.ordinary h a ha.1
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) ha.2) hp.le) hg

end Collatz.Barrier.Plan.Paced
