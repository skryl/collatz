import Collatz.CarryGrowth
import Collatz.CarryVisits

/-!
# Two first-visit limits on the same path

For paths from 5 the exact clock equalities already exclude any earlier
visit. Both limits below use all the vertices of that one path.
-/

namespace Collatz.Carry.Path

open Filter
open scoped Topology

private theorem affine_ratio (p : Path) (hi : Function.Injective p.x) {a : ℝ}
    (ha : Tendsto (fun n => (p.total n : ℝ)/n) atTop (𝓝 a))
    (hg : 0 < a * Real.log 2 - Real.log 3) (b c : ℝ) :
    Tendsto (fun n => ((p.total n : ℝ) + b * n + c) / Real.log (p.x n))
      atTop (𝓝 ((a+b) / (a * Real.log 2 - Real.log 3))) := by
  have hs := (ha.add_const b).add (tendsto_const_div_atTop_nhds_zero_nat c)
  rw [add_zero] at hs
  refine (hs.div (p.log_limit hi ha) hg.ne').congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  change ((p.total n : ℝ)/n + b + c/n) / (Real.log (p.x n)/n) = _
  rw [← div_div_div_cancel_right₀ hn'.ne' ((p.total n : ℝ) + b * n + c)]
  congr 1
  field_simp

theorem shortcut_ratio (p : Path) (hp : p.x 0 = 5) {a : ℝ}
    (ha : Tendsto (fun n => (p.total n : ℝ)/n) atTop (𝓝 a))
    (hg : 0 < a * Real.log 2 - Real.log 3) :
    Tendsto (fun n => (Clock.shortcutVisit 1 (p.x n) : ℝ) / Real.log (p.x n))
      atTop (𝓝 (a / (a * Real.log 2 - Real.log 3))) := by
  simpa only [p.shortcut_time hp, Nat.cast_add, Nat.cast_ofNat, zero_mul, add_zero]
    using p.affine_ratio (p.inj hp) ha hg 0 4

theorem ordinary_ratio (p : Path) (hp : p.x 0 = 5) {a : ℝ}
    (ha : Tendsto (fun n => (p.total n : ℝ)/n) atTop (𝓝 a))
    (hg : 0 < a * Real.log 2 - Real.log 3) :
    Tendsto (fun n => (Clock.visit 1 (p.x n) : ℝ) / Real.log (p.x n))
      atTop (𝓝 ((a+1) / (a * Real.log 2 - Real.log 3))) := by
  simpa only [p.ordinary_time hp, Nat.cast_add, Nat.cast_ofNat, one_mul]
    using p.affine_ratio (p.inj hp) ha hg 1 5

end Collatz.Carry.Path
