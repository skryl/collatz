import Collatz.PacedRapid
import Collatz.BarrierPlanLanding

/-!
# Reusing a timed slope estimate for first landings

Drop a fixed fraction of the current rank in place of the adaptive drop.
The lift is the largest permitted virtual rank in the clock certificate.
Only the number of rounds starting there needs another numerical check.
-/

namespace Collatz.Barrier.Plan.Paced.Cadence

open Finset
open scoped Classical

variable {z : ℝ} (s : Cadence z)

/-- Room for a fixed-drop schedule with the same local estimate. -/
def Cover : Prop :=
  ∀ R ≥ 10000000, ∀ Q ≤ R+R/s.V,
    ∃ b, b * (Q+s.c.mode.scale Q/s.c.mode.extra) ≤ 128*R ∧ Q - R ≤ b * (R/s.c.mode.divisor)

include s in
private theorem local_upper : z ≤ 9659067/10000000 :=
  (le_mul_of_one_le_right (show 0 ≤ z by linarith [s.initial])
    (Real.one_le_rpow (by norm_num) (by positivity))).trans s.upper

noncomputable def relay (h : s.Cover) : Scheme where
  liftRank R := R + R/s.V
  stage R := R
  budget R := 128*R
  duration q := q + s.c.mode.scale q/s.c.mode.extra
  drop q := q/s.c.mode.divisor
  localBase := z
  base := z
  base_ge := s.initial
  local_pos := lt_trans (by norm_num) s.initial
  local_le := s.local_upper.trans (by norm_num)
  scales := by intro R; have := Nat.div_le_self R s.V; have := Nat.zero_le (R/s.V); omega
  duration_mono := by
    intro x y hxy
    exact Nat.add_le_add hxy (Nat.div_le_div_right (s.c.mode.scale_mono hxy))
  drop_mono := by intro x y hxy; exact Nat.div_le_div_right hxy
  room := by
    intro q hq
    cases s.c.mode <;> simp only [Mode.divisor,Mode.extra,Mode.scale] <;> omega
  rounds := h

@[simp] theorem relay_localBase (h : s.Cover) : (s.relay h).localBase = z := rfl

theorem relay_suitable (h : s.Cover) (hw : s.c.w = 0) (hz : 3/4 ≤ z) :
    Suitable (s.relay h) := by
  refine ⟨hz, ?_⟩
  intro R
  have H := s.setup.shift R
  simp only [tuned,Budget.price,hw,Nat.cast_zero,div_zero,Real.rpow_zero,mul_one] at H
  exact le_trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (s.pivot_bounds R).2) H

/-- At rank q invoke the variable estimate with target q−1. This loses
at most one factor of the price, uniformly in q. -/
theorem relay_rate (hc : s.Cover) (hw : s.c.w = 0) (h : Flexible s.c.mode z) : Rate (s.relay hc) := by
  have hv := s.initial
  have hz : 0 < z := lt_trans (by norm_num) hv
  have hle := s.local_upper
  have hpay : 2*z^20 ≤ 1 := (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hz.le hle _) (by norm_num)).trans (by norm_num)
  obtain ⟨K,hK,hb⟩ := blocked_variable s.c h hz hpay
  simp only [Budget.price,hw,Nat.cast_zero,div_zero,Real.rpow_zero,mul_one] at hb
  let L := 10000000+s.c.N
  refine ⟨2*K+2^L,by positivity,fun q => ?_⟩
  change ((blocked (s.relay hc) q).card:ℝ) ≤ _ * _ * z^q
  by_cases hq : L < q
  · have ht : q ≤ s.c.floorRank (q-1) := by
      unfold Budget.floorRank
      have hn := s.c.lift.1
      have : 1 ≤ 2*(q-1)/s.c.N := by
        apply (Nat.le_div_iff_mul_le (by omega : 0 < s.c.N)).2
        unfold L at hq
        omega
      omega
    have he := hb (q-1) (by unfold L at hq; omega) q (by omega) ht
    have hsub : blocked (s.relay hc) q ⊆ blocked (motion s.c (q-1)) q := by
      intro n hn
      obtain ⟨h₀,hb'⟩ := mem_filter.mp hn
      refine mem_filter.mpr ⟨h₀, fun j hj => ?_⟩
      exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide)
        (show q-(motion s.c (q-1)).drop q ≤ q-(s.relay hc).drop q by
          simp only [motion,relay]
          have := Nat.zero_le ((q-(q-1))/s.c.mode.pace); omega)) (hb' j hj)
    apply ((Nat.cast_le (α := ℝ)).mpr (card_le_card hsub)).trans
    apply he.trans
    have hmul : z^(q-1) ≤ 2*z^q := by
      conv_rhs => rw [← Nat.sub_add_cancel (show 1 ≤ q by omega),pow_succ]
      exact le_trans (le_mul_of_one_le_right (by positivity)
        (show 1 ≤ z*2 by linarith)) (le_of_eq (by ring))
    apply (mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ K*2^q)).trans
    rw [show K*2^q*(2*z^q)=2*K*2^q*z^q by ring]
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  have h₀ : (blocked (s.relay hc) q).card ≤ (2:ℕ)^q := (card_filter_le _ _).trans (by simp)
  apply (Nat.cast_le (α := ℝ) |>.mpr h₀).trans
  rw [Nat.cast_pow,Nat.cast_ofNat]
  have hl : (1/2:ℝ)^L ≤ z^q :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_of_not_gt hq)).trans
      (pow_le_pow_left₀ (by norm_num) hv.le _)
  apply le_trans _ (mul_le_mul_of_nonneg_left hl (by positivity))
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity : 0 ≤ 2*K))
      (by positivity)) (by positivity))
  rw [mul_right_comm, ← mul_pow, show (2:ℝ)*(1/2)=1 by norm_num, one_pow,one_mul]

end Collatz.Barrier.Plan.Paced.Cadence
