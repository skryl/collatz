import Collatz.CarryFollow

/-! # Interpolation between scheduled path totals -/

namespace Collatz.Carry.Schedule
open Filter
open scoped Topology

variable {B C : ℕ → ℕ} {a : ℝ}

/-- A weighted average with divergent cumulative weights has the same
limit as its individual ratios. -/
theorem ratio_limit (hb : StrictMono B)
    (h : Tendsto (fun j => ((C (j+1):ℝ) - C j) / ((B (j+1):ℝ) - B j)) atTop (𝓝 a)) :
    Tendsto (fun j => (C j:ℝ) / B j) atTop (𝓝 a) := by
  have htop : Tendsto (fun j => (B j:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hb.tendsto_atTop
  have hpos (j : ℕ) : (0:ℝ) < (B (j+1):ℝ) - B j :=
    sub_pos.mpr (by exact_mod_cast hb (Nat.lt_succ_self j))
  have hbound (D : ℝ) : Tendsto (fun j => D / (B j:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop htop
  apply tendsto_order.mpr
  constructor
  · intro b hb'
    obtain ⟨c,hbc,hc⟩ := exists_between hb'
    obtain ⟨N,hN⟩ := eventually_atTop.mp ((tendsto_order.mp h).1 c hc)
    let D := (C N:ℝ) - c*B N
    have hu (j : ℕ) (hj : N ≤ j) : c*B j + D ≤ C j := by
      induction j, hj using Nat.le_induction with
      | base => unfold D; linarith
      | succ j hj ih => linarith only [ih,(lt_div_iff₀ (hpos j)).mp (hN j hj)]
    filter_upwards [eventually_ge_atTop N, htop.eventually (eventually_gt_atTop 0),
      (tendsto_order.mp (hbound D)).1 (b-c) (by linarith)] with j hj hp hd
    rw [lt_div_iff₀ hp]
    linarith only [hu j hj,(lt_div_iff₀ hp).mp hd]
  · intro b hb'
    obtain ⟨c,hc,hbc⟩ := exists_between hb'
    obtain ⟨N,hN⟩ := eventually_atTop.mp ((tendsto_order.mp h).2 c hc)
    let D := (C N:ℝ) - c*B N
    have hu (j : ℕ) (hj : N ≤ j) : (C j:ℝ) ≤ c*B j + D := by
      induction j, hj using Nat.le_induction with
      | base => unfold D; linarith
      | succ j hj ih => linarith only [ih,(div_lt_iff₀ (hpos j)).mp (hN j hj)]
    filter_upwards [eventually_ge_atTop N, htop.eventually (eventually_gt_atTop 0),
      (tendsto_order.mp (hbound D)).2 (b-c) (by linarith)] with j hj hp hd
    rw [div_lt_iff₀ hp]
    linarith only [hu j hj,(div_lt_iff₀ hp).mp hd]

/-- Monotonicity of the total lets the checkpoint law control all
intermediate times if consecutive checkpoints have ratio tending to 1. -/
theorem interpolate (hb : StrictMono B)
    (hB : Tendsto (fun j => (B (j+1):ℝ) / B j) atTop (𝓝 1))
    (hC : Tendsto (fun j => (C j:ℝ) / B j) atTop (𝓝 a))
    {p : Path} (hp : ∀ n, Live B C n (p.x n) (p.total n)) :
    Tendsto (fun n => (p.total n:ℝ) / n) atTop (𝓝 a) := by
  choose j hj using hp
  have hu : Tendsto j atTop atTop := by
    apply tendsto_atTop.mpr
    intro k
    filter_upwards [eventually_ge_atTop (B k)] with n hn
    exact Nat.le_of_lt_succ (hb.lt_iff_lt.mp (hn.trans_lt (hj n).2.1))
  have hpos : ∀ᶠ k in atTop, 0 < (B k:ℝ) := by
    filter_upwards [hb.tendsto_atTop.eventually (eventually_gt_atTop 0)] with k hk
    exact Nat.cast_pos.mpr hk
  have hpos' : ∀ᶠ k in atTop, 0 < (B (k+1):ℝ) :=
    (tendsto_add_atTop_nat 1).eventually hpos
  have hl : Tendsto (fun k => (C k:ℝ) / B (k+1)) atTop (𝓝 a) := by
    have h := hC.div hB one_ne_zero
    rw [div_one] at h
    refine h.congr' ?_
    filter_upwards [hpos,hpos'] with k hk hk'
    simp only [Pi.div_apply]
    field_simp
  have hr : Tendsto (fun k => (C (k+1):ℝ) / B k) atTop (𝓝 a) := by
    have h := (hC.comp (tendsto_add_atTop_nat 1)).mul hB
    rw [mul_one] at h
    refine h.congr' ?_
    filter_upwards [hpos,hpos'] with k hk hk'
    simp only [Function.comp_apply]
    field_simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hl.comp hu) (hr.comp hu) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_le_div₀ (Nat.cast_nonneg _) (by exact_mod_cast (hj n).2.2.1)
      (Nat.cast_pos.mpr hn) (by exact_mod_cast (hj n).2.1.le)
  · filter_upwards [hu.eventually hpos] with n hn
    exact div_le_div₀ (Nat.cast_nonneg _) (by exact_mod_cast (hj n).2.2.2.1) hn
      (by exact_mod_cast (hj n).1)

end Collatz.Carry.Schedule
