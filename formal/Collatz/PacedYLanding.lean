import Collatz.PacedY
import Collatz.BarrierPlanLanding

/-!
# First landings from the variable-length slope estimate

The prior landing estimate has no clock restriction. For this part
a fixed descent of q/5550 suffices, since the 64-step clock has
already been established with the variable drop.
-/

namespace Collatz.Barrier.Strong.Y

open Finset Collatz.Descent Collatz.Mean
open scoped Classical

/-- Fixed local stages for the unrestricted first-landing argument. -/
noncomputable def relay : Plan.Scheme where
  liftRank R := R + R/62
  stage R := R
  budget R := 100*R
  duration q := q + q/12
  drop q := q/5550
  localBase := 965374/1000000
  base := 965374/1000000
  base_ge := by norm_num
  local_pos := by norm_num
  local_le := by norm_num
  scales := by intro R; omega
  duration_mono := by intro x y h; dsimp; omega
  drop_mono := by intro x y h; dsimp; omega
  room := by intro q h; omega
  rounds := by
    intro R hR Q hQ
    exact ⟨90,by omega,by omega⟩

theorem relay_suitable : Plan.Suitable relay := by
  refine ⟨by norm_num [relay], ?_⟩
  intro R
  let a : ℝ := 9659067/10000000
  let z : ℝ := 965374/1000000
  have ha : 0 < a := by unfold a; norm_num
  have hz : 0 < z := by unfold z; norm_num
  have hh : a^63 ≤ z^62 := by unfold a z; norm_num
  have ht : a^(R+R/62+1) ≤ z^R := by
    apply le_of_pow_le_pow_left₀ (by decide : 62 ≠ 0) (by positivity)
    rw [← pow_mul, pow_right_comm z]
    exact (pow_le_pow_of_le_one ha.le (by unfold a; norm_num)
      (by omega : 63*R ≤ (R + R/62 + 1)*62)).trans (by
        rw [pow_mul]
        exact pow_le_pow_left₀ (by positivity) hh _)
  rw [pow_succ] at ht
  change a^(R+R/62) ≤ 2*z^R
  unfold a at *
  linarith only [ht, show 0 ≤ (9659067/10000000:ℝ)^(R+R/62) by positivity]

/-- At rank q use the variable bound with target q−1, so the
extra allowance vanishes. Only one factor of the base is lost. -/
theorem relay_rate (h : UniformRate) : Plan.Rate relay := by
  let z : ℝ := 965374/1000000
  have hz : 0 < z := by unfold z; norm_num
  obtain ⟨K,hK,hb⟩ := Plan.Paced.blocked_variable mainBudget
    (flexible_of_uniform h) (by norm_num) (by norm_num)
  let L : ℕ := 10000000
  refine ⟨2*K+2^L,by positivity,fun q => ?_⟩
  change ((Plan.blocked relay q).card:ℝ) ≤ _ * _ * z^q
  by_cases hq : L < q
  · have ht : q ≤ mainBudget.floorRank (q-1) := by
      dsimp [mainBudget,Plan.Paced.Budget.floorRank]
      unfold L at hq
      omega
    have he := hb (q-1) (by unfold L at hq; omega) q (by omega) ht
    rw [show mainBudget.price (965374/1000000) = z by
      norm_num [z, mainBudget, Plan.Paced.Budget.price]] at he
    have hsub : Plan.blocked relay q ⊆
        Plan.blocked (Plan.Paced.motion mainBudget (q-1)) q := by
      intro n hn
      obtain ⟨h₀,hb'⟩ := mem_filter.mp hn
      refine mem_filter.mpr ⟨h₀, fun j hj => ?_⟩
      simpa only [Plan.Paced.motion,mainBudget,Plan.Paced.Mode.divisor,relay,
        Nat.div_zero, show (q-(q-1))/20 = 0 by omega, add_zero] using hb' j hj
    apply ((Nat.cast_le (α := ℝ)).mpr (card_le_card hsub)).trans
    apply he.trans
    have hmul : z^(q-1) ≤ 2*z^q := by
      conv_rhs => rw [← Nat.sub_add_cancel (show 1 ≤ q by omega),pow_succ]
      exact le_trans (le_mul_of_one_le_right (by positivity)
        (show 1 ≤ z*2 by unfold z; norm_num)) (le_of_eq (by ring))
    apply (mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ K*2^q)).trans
    rw [show K*2^q*(2*z^q)=2*K*2^q*z^q by ring]
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  have h₀ : (Plan.blocked relay q).card ≤ (2:ℕ)^q := (card_filter_le _ _).trans (by simp)
  apply (Nat.cast_le (α := ℝ) |>.mpr h₀).trans
  rw [Nat.cast_pow,Nat.cast_ofNat]
  have hl : (1/2:ℝ)^L ≤ z^q :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_of_not_gt hq)).trans
      (pow_le_pow_left₀ (by norm_num) (by unfold z; norm_num) _)
  apply le_trans _ (mul_le_mul_of_nonneg_left hl (by positivity))
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity : 0 ≤ 2*K))
      (by positivity)) (by positivity))
  rw [mul_right_comm, ← mul_pow, show (2:ℝ)*(1/2)=1 by norm_num, one_pow,one_mul]

theorem uniform_prior (h : UniformRate) (c : ℝ) (hc : 1 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℕ, ∀ X ≥ 2^R, ∀ A : Finset ℕ,
      (((Icc 1 X).filter (BadLanding R A)).card:ℝ) ≤ K * X * c^R *
        ((965374/1000000:ℝ)^R + A.card / (2:ℝ)^R) :=
  Plan.uniform_prior relay relay_suitable (relay_rate h) c hc

theorem paced_landing (h : UniformRate) (c : ℝ) (hc : 1 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℕ, ∀ X ≥ 2^R, ∀ A : Finset ℕ,
      (((Icc 1 X).filter (Rejected R A (64*(X.log2+1)))).card : ℝ) ≤
        K * X * c^R * ((965374/1000000:ℝ)^R + A.card / (2:ℝ)^R) :=
  Plan.landing_of_avoidance relay relay_suitable (relay_rate h) le_rfl
    (fun X => 64*(X.log2+1)) (paced_avoidance h) c hc

end Collatz.Barrier.Strong.Y
