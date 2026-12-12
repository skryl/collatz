import Collatz.PacedRapid
import Collatz.BarrierPlanLanding
import Collatz.BarrierPlanPowers
import Collatz.BranchApplication

/-!
# First landings and label masses for adaptive schedules

For a full crossing we can use the adaptive reserve estimate directly,
even when a fixed-drop path would run out of time. Compressing the
labels only needs one rank drop. Take its target to be the preceding
rank and charge at most a factor of two for this change of index.
-/

namespace Collatz.Barrier.Plan.Paced.Cadence

open Finset Collatz.Descent Collatz.Mean Collatz.Branch
open scoped Classical

variable {z : ℝ} (s : Cadence z)

theorem tuned_suitable (hz : 3/4 ≤ z) : Suitable s.tuned := by
  constructor
  · exact hz.trans (le_mul_of_one_le_right (by linarith)
      (Real.one_le_rpow (by norm_num) (by positivity)))
  intro R
  have h : s.tuned.stage R ≤ s.tuned.liftRank R := (s.tuned.scales R).2.1
  exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) h).trans (s.setup.shift R)

theorem tuned_one (h : Flexible s.c.mode z) (hN : s.c.N ≤ 20000000) : OneRate s.tuned := by
  have hz : 0 < z := lt_trans (by norm_num) s.initial
  have hle : z ≤ 9659067/10000000 :=
    (le_mul_of_one_le_right hz.le (Real.one_le_rpow (by norm_num) (by positivity))).trans s.upper
  have hpay : 2*z^20 ≤ 1 := (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hz.le hle _) (by norm_num)).trans (by norm_num)
  obtain ⟨K,hK,hb⟩ := blocked_variable s.c h hz hpay
  refine ⟨2*K,by positivity,fun q hq => ⟨motion s.c (q-1),?_⟩⟩
  have ht : q ≤ s.c.floorRank (q-1) := by
    have hn := s.c.lift.1
    have hd : 1 ≤ 2*(q-1)/s.c.N := (Nat.le_div_iff_mul_le (by omega : 0 < s.c.N)).2 (by omega)
    unfold Budget.floorRank
    omega
  apply (hb (q-1) (by omega) _ (by omega) ht).trans
  change K * (2:ℝ)^q * s.tuned.localBase^(q-1) ≤ _
  have hmul : s.tuned.localBase^(q-1) ≤ 2*s.tuned.localBase^q := by
    have h₀ : 1/2 < s.tuned.localBase := s.tuned.base_ge
    conv_rhs => rw [← Nat.sub_add_cancel (show 1 ≤ q by omega), pow_succ]
    exact le_trans (le_mul_of_one_le_right (pow_nonneg s.tuned.local_pos.le _)
      (show 1 ≤ s.tuned.localBase*2 by linarith)) (le_of_eq (by ring))
  exact (mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ K*2^q)).trans_eq (by ring)

theorem tuned_prior (h : Flexible s.c.mode z) (hz : 3/4 ≤ z)
    (c : ℝ) (hc : 1 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℕ, ∀ X ≥ 2^R, ∀ A : Finset ℕ,
      (((Icc 1 X).filter (BadLanding R A)).card:ℝ) ≤ K * X * c^R *
        ((s.c.price z)^R + A.card / (2:ℝ)^R) :=
  uniform_prior_local s.tuned (s.tuned_suitable hz) (s.local_estimate h) c hc

theorem tuned_landing (h : Flexible s.c.mode z) (hz : 3/4 ≤ z)
    (c : ℝ) (hc : 1 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℕ, ∀ X ≥ 2^R, ∀ A : Finset ℕ,
      (((Icc 1 X).filter (Rejected R A (s.C*(X.log2+1)))).card : ℝ) ≤
        K * X * c^R * ((s.c.price z)^R + A.card / (2:ℝ)^R) :=
  landing_of_avoidance_local s.tuned (s.tuned_suitable hz) (s.local_estimate h)
    le_rfl (fun X => s.C*(X.log2+1)) (s.avoidance h) c hc

theorem tuned_mass (h : Flexible s.c.mode z) (hz : 3/4 ≤ z) (hN : s.c.N ≤ 20000000)
    {r p₀ : ℝ} (hr : s.c.price z < r) (hp₀ : 0 < p₀)
    (hg : r * (2:ℝ)^(1-p₀) < 1) :
    ∃ a b : ℕ → ℝ, (∀ j, HasDensity (Member j) (a j)) ∧
      (∀ m, HasDensity (Component m) (b m)) ∧ HasSum a (b 1) ∧ HasSum b 1 ∧
      ∀ p : ℝ, p₀ ≤ p → p < 1 →
        Summable (fun j => (a j)^p) ∧ Summable (fun m => (b m)^p) := by
  obtain ⟨a,ha⟩ := exists_masses
  obtain ⟨b,hb,hd,hc,_⟩ := component_law
  have ht := fun j => (ha j).1
  refine ⟨a,b,ht,hc,branch_sum ht hd,hb,?_⟩
  intro p hp h₁
  have h₂ : 0 < 1-p := by linarith
  have h₃ : 1-p < 1 := by linarith
  have hr₀ : 0 < r := s.tuned.local_pos.trans hr
  have he : r * (2:ℝ)^(1-p) < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (show 1-p ≤ 1-p₀ by linarith)) hr₀.le) hg
  have h' := s.tuned_suitable hz
  have hl := s.local_estimate h
  have hu := s.tuned_one h hN
  simpa only [show 1-(1-p) = p by ring] using
    And.intro (terminal_power_sum_local s.tuned h' hl hu hr h₂ h₃ he ht)
      (component_power_sum_local s.tuned h' hl hu hr h₂ h₃ he hc)

end Collatz.Barrier.Plan.Paced.Cadence
