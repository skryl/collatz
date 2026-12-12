import Collatz.CarryTreeScale

/-! # Selecting the common two clocks for the branching construction -/

namespace Collatz.Carry.Tree
open Filter Clock
open scoped Topology

variable {d g x : ℕ → ℕ} {δ ρ : ℝ}

theorem scale_compare (hd : Tendsto (fun X : ℕ => (d X:ℝ)/Real.log X) atTop (𝓝 δ))
    (h : 6*(δ+ρ)*Real.log 2 < 1) (hp : 0 < exponent δ ρ)
    (hx : Tendsto (fun X : ℕ => Real.log (x X) / Real.log X) atTop (𝓝 (exponent δ ρ))) :
    ∀ᶠ X : ℕ in atTop, 20*3^(d X+2) ≤ x X := by
  have hc : Tendsto (fun X : ℕ => Real.log ((20:ℝ)*3^(d X+2))/Real.log X)
      atTop (𝓝 (δ*Real.log 3)) := by
    have h₁ := (hd.mul_const (Real.log 3)).add (scale_zero (Real.log 20+2*Real.log 3))
    rw [add_zero] at h₁
    refine h₁.congr fun X => ?_
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow]
    push_cast
    ring
  have hl : δ*Real.log 3 < exponent δ ρ := by unfold exponent; linarith
  filter_upwards [hc.eventually_lt hx hl, (ratio_top hp hx).eventually (eventually_gt_atTop 0),
    Tree.log_top.eventually (eventually_gt_atTop 0)] with X he hu hv
  have hh := (div_lt_div_iff_of_pos_right hv).mp he
  exact_mod_cast ((Real.log_lt_log_iff (by positivity) (by positivity)).mp hh).le

theorem spend_spec {X : ℕ} (hp : 0 < x X) (hle : x X ≤ start d g X) :
    allowance d g X ≤ spend d x X ∧ top d X < 2*(2^spend d x X * x X) ∧
      2^spend d x X*x X ≤ top d X := by
  have h₀ : x X ≤ top d X := hle.trans (Nat.div_le_self _ _)
  have hd : 0 < top d X / x X := Nat.div_pos h₀ hp
  refine ⟨?_,?_,Nat.mul_le_of_le_div _ _ _ (Nat.pow_log_le_self 2 hd.ne')⟩
  · apply (Nat.le_log_iff_pow_le (by decide : 1 < 2) hd.ne').mpr
    rw [Nat.le_div_iff_mul_le hp,mul_comm]
    exact Nat.mul_le_of_le_div _ _ _ hle
  · have h := (Nat.div_lt_iff_lt_mul hp).mp
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (top d X/x X))
    rwa [pow_succ',mul_assoc] at h

theorem spend_limit (hd : Tendsto (fun X : ℕ => (d X:ℝ)/Real.log X) atTop (𝓝 δ))
    (hg : Tendsto (fun X : ℕ => (3:ℝ)^g X / Real.log X) atTop (𝓝 ρ))
    (hp : 0 < exponent δ ρ)
    (hx : Tendsto (fun X : ℕ => Real.log (x X) / Real.log X) atTop (𝓝 (exponent δ ρ)))
    (hle : ∀ᶠ X : ℕ in atTop, x X ≤ start d g X) :
    Tendsto (fun X : ℕ => (spend d x X:ℝ)/Real.log X) atTop (𝓝 (6*(δ+ρ))) := by
  have hb : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hu := ((top_limit hd).sub hx).div_const (Real.log 2)
  rw [show (1+δ*Real.log 3-exponent δ ρ)/Real.log 2 = 6*(δ+ρ) by
    unfold exponent; rw [sub_sub_cancel, mul_div_cancel_right₀ _ hb.ne']] at hu
  have hpos := (ratio_top hp hx).eventually (eventually_gt_atTop 0)
  have hl := Tree.log_top.eventually (eventually_gt_atTop 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (cost_limit hd hg) hu ?_ ?_
  · filter_upwards [hle,hpos,hl] with X hX hp' hl'
    exact div_le_div_of_nonneg_right (by exact_mod_cast (spend_spec hp' hX).1) hl'.le
  · filter_upwards [hle,hpos,hl] with X hX hp' hl'
    have hh := Real.log_le_log (by positivity : (0:ℝ)<2^(spend d x X)*x X)
      (by exact_mod_cast (spend_spec hp' hX).2.2 : (2:ℝ)^(spend d x X)*x X ≤ top d X)
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow] at hh
    field_simp
    linarith only [hh]

/-- One pair of clocks occurs in every unit residue and varies from the
input clocks by the assigned costs, up to absolute errors. -/
theorem place (hd : Tendsto (fun X : ℕ => (d X:ℝ)/Real.log X) atTop (𝓝 δ))
    (hg : ∀ X, 0 < g X) (h : 6*(δ+ρ)*Real.log 2 < 1) (hp : 0 < exponent δ ρ)
    (hx : Tendsto (fun X : ℕ => Real.log (x X) / Real.log X) atTop (𝓝 (exponent δ ρ)))
    (h₀ : ∀ᶠ X : ℕ in atTop, x X ≤ start d g X ∧ x X%3 ≠ 0 ∧ x X%2 = 1 ∧ ReachesTarget 1 (x X)) :
    ∃ u v : ℕ → ℕ, ∀ᶠ X : ℕ in atTop, Abundant X (d X) (g X) (u X) (v X) ∧
      shortcutVisit 1 (x X) + spend d x X ≤ u X ∧
      u X ≤ shortcutVisit 1 (x X) + spend d x X + 2 ∧
      visit 1 (x X) + spend d x X + d X ≤ v X ∧
      v X ≤ visit 1 (x X) + spend d x X + d X + 5 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((scale_compare hd h hp hx).and (h₀.and ((ratio_top hp hx).eventually (eventually_gt_atTop 0))))
  have hh (X : ℕ) (hX : N ≤ X) : ∃ u v, Abundant X (d X) (g X) u v ∧
      shortcutVisit 1 (x X) + spend d x X ≤ u ∧
      u ≤ shortcutVisit 1 (x X) + spend d x X + 2 ∧
      visit 1 (x X) + spend d x X + d X ≤ v ∧
      v ≤ visit 1 (x X) + spend d x X + d X + 5 := by
    obtain ⟨hb,⟨hl,hu,ho,hr⟩,hp'⟩ := hN X hX
    obtain ⟨hs,ht,ht'⟩ := spend_spec hp' hl
    exact fill hb hu ho hr (hg X) hs ht ht'
  choose! u v huv using hh
  exact ⟨u,v,eventually_atTop.mpr ⟨N,huv⟩⟩

end Collatz.Carry.Tree
