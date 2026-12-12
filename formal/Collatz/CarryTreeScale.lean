import Collatz.CarryAbundant
import Collatz.CarryCeiling

/-! # Logarithmic scales for a branching family of inverse paths -/

namespace Collatz.Carry.Tree
open Filter
open scoped Topology

variable {d g x : ℕ → ℕ} {δ ρ : ℝ}

def top (d : ℕ → ℕ) (X : ℕ) := 3^(d X+2)*X

def allowance (d g : ℕ → ℕ) (X : ℕ) := 6*d X + 2*3^(g X+1) + 3

def start (d g : ℕ → ℕ) (X : ℕ) := top d X / 2^allowance d g X

def spend (d x : ℕ → ℕ) (X : ℕ) := Nat.log 2 (top d X / x X)

noncomputable def exponent (δ ρ : ℝ) := 1 + δ * Real.log 3 - 6*(δ+ρ)*Real.log 2

theorem exponent_pos (h : 6*(δ+ρ)*Real.log 2 < 1) (hd : 0 ≤ δ) : 0 < exponent δ ρ := by
  have h₁ : 0 ≤ δ * Real.log 3 := mul_nonneg hd (Real.log_nonneg (by norm_num))
  unfold exponent
  linarith only [h,h₁]

theorem log_top : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem scale_zero (x : ℝ) : Tendsto (fun X : ℕ => x/Real.log X) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop Tree.log_top

theorem top_limit (hd : Tendsto (fun X : ℕ => (d X:ℝ)/Real.log X) atTop (𝓝 δ)) :
    Tendsto (fun X : ℕ => Real.log (top d X)/Real.log X) atTop (𝓝 (1+δ*Real.log 3)) := by
  have h := ((hd.add (scale_zero 2)).mul_const (Real.log 3)).const_add 1
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with X hX
  have hp : 0 < Real.log X := Real.log_pos (by exact_mod_cast hX)
  unfold top
  push_cast
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow]
  push_cast
  field_simp
  ring

theorem cost_limit (hd : Tendsto (fun X : ℕ => (d X:ℝ)/Real.log X) atTop (𝓝 δ))
    (hg : Tendsto (fun X : ℕ => (3:ℝ)^g X / Real.log X) atTop (𝓝 ρ)) :
    Tendsto (fun X : ℕ => (allowance d g X:ℝ)/Real.log X) atTop (𝓝 (6*(δ+ρ))) := by
  have h := ((hd.add hg).const_mul 6).add (scale_zero 3)
  rw [add_zero] at h
  refine h.congr (fun X => ?_)
  unfold allowance
  push_cast
  rw [pow_succ]
  ring

theorem ratio_top {y : ℕ → ℕ} {b : ℝ} (hb : 0 < b)
    (h : Tendsto (fun n : ℕ => Real.log (y n)/Real.log n) atTop (𝓝 b)) :
    Tendsto y atTop atTop := by
  have htop : Tendsto (fun n => Real.log (y n)) atTop atTop := by
    refine (h.pos_mul_atTop hb Tree.log_top).congr' ?_
    filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
    exact div_mul_cancel₀ _ (Real.log_pos (by exact_mod_cast hn : (1:ℝ) < n)).ne'
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [htop.eventually (eventually_gt_atTop (Real.log (k+1))),
    htop.eventually (eventually_gt_atTop 0)] with n hn hn'
  have hp : 0 < y n := Nat.pos_of_ne_zero fun he => by simp [he] at hn'
  have hl := (Real.log_lt_log_iff (by positivity) (by positivity)).mp hn
  have : k+1 < y n := by exact_mod_cast hl
  omega

theorem start_limit (hd : Tendsto (fun X : ℕ => (d X:ℝ)/Real.log X) atTop (𝓝 δ))
    (hg : Tendsto (fun X : ℕ => (3:ℝ)^g X / Real.log X) atTop (𝓝 ρ))
    (hp : 0 < exponent δ ρ) :
    Tendsto (fun X : ℕ => Real.log (start d g X)/Real.log X) atTop (𝓝 (exponent δ ρ)) := by
  let A := top d
  let M := allowance d g
  have h₁ : Tendsto (fun X : ℕ =>
      (Real.log (A X) - M X * Real.log 2)/Real.log X) atTop (𝓝 (exponent δ ρ)) := by
    refine ((top_limit hd).sub ((cost_limit hd hg).mul_const (Real.log 2))).congr (fun X => ?_)
    simp only [A,M]
    ring
  have h₂ := h₁.sub (scale_zero (Real.log 2))
  rw [sub_zero] at h₂
  have hu : ∀ᶠ X : ℕ in atTop, 0 < start d g X := by
    filter_upwards [(tendsto_order.mp h₁).1 _ hp,eventually_gt_atTop 1] with X hX hx
    have hl : 0 < Real.log X := Real.log_pos (by exact_mod_cast hx)
    have hA : 0 < A X := by unfold A top; positivity
    have hd' : (2:ℝ)^(M X) < A X := by
      rw [← Real.log_lt_log_iff (by positivity) (by positivity),Real.log_pow]
      exact sub_pos.mp ((lt_div_iff₀ hl).mp hX |>.trans_eq' (zero_mul _))
    exact Nat.div_pos (by exact_mod_cast hd'.le) (by positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₂ h₁ ?_ ?_
  · filter_upwards [hu,eventually_gt_atTop 1] with X hX hx
    have hl : 0 < Real.log X := Real.log_pos (by exact_mod_cast hx)
    let y := start d g X
    have hA : 0 < A X := by unfold A top; positivity
    have hb : A X ≤ 2^(M X+1)*y := by
      rw [pow_succ,mul_assoc]
      exact (Nat.lt_mul_div_succ _ (by positivity : 0 < 2^(M X))).le.trans
        (Nat.mul_le_mul_left _ (show y+1 ≤ 2*y by unfold y; omega))
    have hh := Real.log_le_log (by positivity : (0:ℝ) < A X)
      (by exact_mod_cast hb : (A X:ℝ) ≤ 2^(M X+1)*y)
    rw [Real.log_mul (by positivity) (by exact_mod_cast hX.ne'),Real.log_pow] at hh
    push_cast at hh
    change _ / Real.log X - _ / Real.log X ≤ Real.log y / Real.log X
    rw [← sub_div]
    apply div_le_div_of_nonneg_right _ hl.le
    linarith only [hh]
  · filter_upwards [hu,eventually_gt_atTop 1] with X hX hx
    have hl : 0 < Real.log X := Real.log_pos (by exact_mod_cast hx)
    have hb : 2^(M X)*start d g X ≤ A X := Nat.mul_div_le _ _
    have hh := Real.log_le_log (by positivity : (0:ℝ) < 2^(M X)*start d g X)
      (by exact_mod_cast hb : (2:ℝ)^(M X)*start d g X ≤ A X)
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow] at hh
    apply div_le_div_of_nonneg_right _ hl.le
    linarith only [hh]

end Collatz.Carry.Tree
