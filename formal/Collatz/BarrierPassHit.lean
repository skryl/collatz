import Collatz.BarrierPassSites
import Collatz.BarrierPassPower
import Collatz.MeanLanding

/-!
# First landings at arbitrary dates

A prescribed set A may contain every possible first landing,
including landings delayed beyond the fast deadline.
-/

namespace Collatz.Barrier

open Finset Collatz.Descent Collatz.Mean
open scoped Classical

private theorem prior_pool {R Q n t : ℕ} {A : Finset ℕ} (hR : 10000000 ≤ R)
    (hr : R ≤ Q) (hn : 0 < n) (h : BadLanding R A n) :
    Rejected Q (pool R Q A) t n := by
  intro i ht hf
  have hi : 0 < shortcut^[i] n := by
    clear hf ht
    induction i with
    | zero => exact hn
    | succ i ih => rw [Function.iterate_succ_apply']; exact shortcut_pos ih
  apply pool_mem hR (mem_Icc.mpr ⟨hi,hf.1⟩)
  intro j _ hj
  rw [← Function.iterate_add_apply]
  apply h
  refine ⟨?_,?_⟩
  · rw [Function.iterate_add_apply]
    exact hj.1
  intro u hu
  by_cases hlt : u < i
  · exact (Nat.pow_le_pow_right (by decide : 0<2) hr).trans_lt (hf.2 u hlt)
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le' (le_of_not_gt hlt)
  rw [Function.iterate_add_apply]
  exact hj.2 v (by omega)

private theorem choose (c : ℝ) (hc : 1 < c) :
    ∃ d H : ℝ, 1 < d ∧ 0 < H ∧ d^6 = c ∧ ∀ R : ℕ, (R+1:ℝ) ≤ H*d^R := by
  let d := c ^ (((6:ℕ):ℝ)⁻¹)
  have hd : 1 < d := Real.one_lt_rpow hc (by norm_num)
  have hd' := sub_pos.mpr hd
  refine ⟨d,1+1/(d-1),hd,by positivity,?_,?_⟩
  · exact Real.rpow_inv_natCast_pow (by linarith) (by decide)
  intro R
  have h₁ : 1 ≤ d^R := one_le_pow₀ hd.le
  have h₂ : (R:ℝ) ≤ 1 / (d-1) * d^R := by
    have hpow := one_add_mul_le_pow (show -2 ≤ d - 1 by linarith) R
    rw [show 1 + (d-1) = d by ring] at hpow
    rw [div_mul_eq_mul_div, one_mul]
    exact (le_div_iff₀ hd').mpr (by linarith)
  linarith only [h₁,h₂]

theorem cost_pos (R : ℕ) (A : Finset ℕ) : 0 < cost R A := by
  unfold cost
  positivity

private theorem charges (h : Rate) (c : ℝ) (hc : 1 < c) :
    ∃ d C : ℝ, 1 < d ∧ 0 < C ∧ ∀ R ≥ 10000000, ∀ Q : ℕ, R ≤ Q → Q ≤ liftRank R →
      ∀ A : Finset ℕ, d^liftRank R * ((9659067/10000000:ℝ)^liftRank R +
        (pool R Q A).card / (2:ℝ)^Q) ≤ C * c^R * cost R A := by
  obtain ⟨d,H,hd,hH,he,hs⟩ := choose c hc
  obtain ⟨K,hK,hb⟩ := pool_card h
  have hd' : 0 < d := by linarith
  refine ⟨d,2+K*H^4,hd,by positivity,?_⟩
  intro R hR Q hr hQ A
  have hw := cost_pos R A
  have h₁ : (pool R Q A).card / (2:ℝ)^Q ≤ K * (H*d^R)^4 * cost R A := by
    rw [div_le_iff₀ (by positivity)]
    apply (hb R hR Q hr hQ A).trans
    rw [mul_right_comm _ ((2:ℝ)^Q)]
    have ht := hs R
    gcongr
  have h₂ : d^liftRank R ≤ (d^R)^2 := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hd.le (by unfold liftRank; omega)
  have h₃ : 2 * (9658895/10000000:ℝ)^R ≤ 2 * (d^R)^4 * cost R A := by
    exact mul_le_mul (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (one_le_pow₀ hd.le)))
      (le_add_of_nonneg_right (by positivity)) (by positivity) (by positivity)
  apply (mul_le_mul h₂ (add_le_add ((lift_compare R).trans h₃) h₁)
    (by positivity) (by positivity)).trans_eq
  rw [← he,pow_right_comm d 6 R]
  ring

private theorem prior_small {R L : ℕ} (h : R ≤ L) {c : ℝ} (hc : 1 < c) (X : ℕ)
    (A : Finset ℕ) :
    (((Icc 1 X).filter (BadLanding R A)).card:ℝ) ≤ 2^L * X * c^R * cost R A := by
  have hcp : 0 < c := by linarith
  have hl : (1/2:ℝ)^L ≤ cost R A := by
    apply (pow_le_pow_of_le_one (by norm_num) (by norm_num) h).trans
    apply (pow_le_pow_left₀ (by norm_num) (by norm_num : (1/2:ℝ) ≤ 9658895/10000000) R).trans
    exact le_add_of_nonneg_right (by positivity)
  apply (Nat.cast_le (α := ℝ) |>.mpr ((card_filter_le _ _).trans
    (show (Icc 1 X).card ≤ X by simp))).trans
  calc
    (X:ℝ) = 2^L * X * (1/2:ℝ)^L := by
      rw [mul_right_comm, ← mul_pow, show (2:ℝ)*(1/2)=1 by norm_num, one_pow, one_mul]
    _ ≤ _ := mul_le_mul (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hc.le))
      hl (by positivity) (by positivity)

/-- Uniform over sets A, including destinations reached arbitrarily late. -/
theorem uniform_prior (h : Rate) (c : ℝ) (hc : 1 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℕ, ∀ X ≥ 2^R, ∀ A : Finset ℕ,
      (((Icc 1 X).filter (BadLanding R A)).card:ℝ) ≤ K * X * c^R * cost R A := by
  obtain ⟨d,C,hd,hC,hs⟩ := charges h c hc
  obtain ⟨K,hK,hp⟩ := Passage.uniform_landing d hd
  have hcp : 0 < c := by linarith
  let L : ℕ := 10000000
  have hL : (0:ℝ) < 2^L := by positivity
  refine ⟨K*C+2*C+2^L,by positivity,?_⟩
  intro R X hX A
  have hw := cost_pos R A
  by_cases hR : L ≤ R
  · have hxx : 0 < X := (Nat.two_pow_pos R).trans_le hX
    by_cases hx : 2^liftRank R ≤ X
    · have ha : 8 ≤ liftRank R := by unfold liftRank; unfold L at hR; omega
      have ht : R ≤ liftRank R := by unfold liftRank;omega
      have hb := hp (liftRank R) ha X hx (pool R (liftRank R) A)
      apply le_trans _ (hb.trans ?_)
      · apply Nat.cast_le.mpr
        apply card_le_card
        intro n hn
        obtain ⟨hn,hm⟩ := mem_filter.mp hn
        exact mem_filter.mpr ⟨hn,prior_pool hR ht (mem_Icc.mp hn).1 hm⟩
      rw [mul_assoc (K*X)]
      apply (mul_le_mul_of_nonneg_left (hs R hR _ ht le_rfl A)
        (by positivity : 0 ≤ K * X)).trans
      rw [← mul_assoc,← mul_assoc,mul_right_comm K]
      gcongr
      exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right hL.le)
    · let Q := X.log2+1
      have hr : X < 2^Q := (Nat.log2_lt hxx.ne').mp (Nat.lt_succ_self X.log2)
      have hl : R ≤ Q := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (hX.trans hr.le)
      have hu : Q ≤ liftRank R := (Nat.log2_lt hxx.ne').mpr (lt_of_not_ge hx)
      have hv : (Icc 1 X).filter (BadLanding R A) ⊆ pool R Q A := by
        intro n hn
        obtain ⟨hn,hm⟩ := mem_filter.mp hn
        obtain ⟨hl',hu'⟩ := mem_Icc.mp hn
        exact pool_mem hR (mem_Icc.mpr ⟨hl',hu'.trans hr.le⟩) (fun i _ hi => hm i hi)
      have hb : (pool R Q A).card / (2:ℝ)^Q ≤ C * c^R * cost R A := by
        apply le_trans _ (hs R hR Q hl hu A)
        apply le_trans _ (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hd.le))
        exact le_add_of_nonneg_left (by positivity)
      rw [div_le_iff₀ (by positivity)] at hb
      have hz : (2:ℝ)^Q ≤ 2*X := by
        have hx' : 2^Q ≤ 2*X := by
          rw [show Q = X.log2+1 from rfl,pow_succ,mul_comm]
          exact Nat.mul_le_mul_left _ (Nat.log2_self_le hxx.ne')
        exact_mod_cast hx'
      apply ((Nat.cast_le (α := ℝ) |>.mpr (card_le_card hv)).trans hb).trans
      calc
        _ ≤ C * c^R * cost R A * (2*X) := by gcongr
        _ = 2*C*X*c^R*cost R A := by ring
        _ ≤ _ := by
          gcongr
          exact (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right hL.le)
  · apply (prior_small (le_of_not_ge hR) hc X A).trans
    gcongr
    exact le_add_of_nonneg_left (by positivity)

end Collatz.Barrier
