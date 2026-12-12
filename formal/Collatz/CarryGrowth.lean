import Collatz.CarryPath
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# Height growth on a single inverse chain

The one-step logarithmic loss goes to zero on every injective path of
positive integers. Its Cesàro mean therefore disappears in the height
exponent, without any assumption on the sizes of individual labels.
-/

namespace Collatz.Carry

open Filter Finset
open scoped Topology

theorem growth_pos {κ a : ℝ} (hκ : 1 < κ) (he : entropy κ = Real.log 3)
    (ha : κ ≤ a) : 0 < a * Real.log 2 - Real.log 3 :=
  sub_pos.mpr ((root_growth hκ he).trans_le
    (mul_le_mul_of_nonneg_right ha (Real.log_nonneg (by norm_num))))

namespace Path

noncomputable def loss (p : Path) (n : ℕ) : ℝ :=
  Real.log (1 + 1 / (3 * (p.x (n+1) : ℝ)))

theorem log_step (p : Path) (n : ℕ) :
    Real.log (p.x (n+1)) = Real.log (p.x n) + p.e n * Real.log 2 -
      Real.log 3 - p.loss n := by
  have hx : (0:ℝ) < p.x n := by exact_mod_cast p.x_pos n
  have hy : (0:ℝ) < p.x (n+1) := by exact_mod_cast p.x_pos (n+1)
  have hs : (2:ℝ) ^ p.e n * p.x n = 3 * p.x (n+1) + 1 := by
    exact_mod_cast p.step n
  have hl : (2:ℝ) ^ p.e n * p.x n =
      3 * (p.x (n+1) : ℝ) * (1 + 1 / (3 * (p.x (n+1) : ℝ))) := by
    rw [hs]
    field_simp
  have h := congrArg Real.log hl
  rw [Real.log_mul (by positivity) hx.ne', Real.log_pow,
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) hy.ne'] at h
  unfold loss
  linarith only [h]

theorem log_eq (p : Path) (n : ℕ) :
    Real.log (p.x n) = Real.log (p.x 0) + (p.total n : ℝ) * Real.log 2 -
      (n:ℝ) * Real.log 3 - ∑ i ∈ range n, p.loss i := by
  induction n with
  | zero => simp [p.zero]
  | succ n ih =>
    rw [p.log_step, ih, p.succ, sum_range_succ]
    push_cast
    ring

theorem loss_limit (p : Path) (hi : Function.Injective p.x) :
    Tendsto p.loss atTop (𝓝 0) := by
  have hx : Tendsto p.x atTop atTop := by
    simpa only [Nat.cofinite_eq_atTop] using hi.tendsto_cofinite
  have hy : Tendsto (fun n => (p.x (n+1) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (hx.comp (tendsto_add_atTop_nat 1))
  have hd : Tendsto (fun n => 1 / (3 * (p.x (n+1) : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hy.const_mul_atTop (by norm_num))
  have hl := ((tendsto_const_nhds (x := (1:ℝ))).add hd).log (by norm_num)
  unfold loss
  simpa [Pi.add_def] using hl

theorem log_limit (p : Path) (hi : Function.Injective p.x) {a : ℝ}
    (ha : Tendsto (fun n => (p.total n : ℝ)/n) atTop (𝓝 a)) :
    Tendsto (fun n => Real.log (p.x n) / n) atTop (𝓝 (a * Real.log 2 - Real.log 3)) := by
  have hl := (((tendsto_const_div_atTop_nhds_zero_nat (Real.log (p.x 0))).add
    (ha.mul_const (Real.log 2))).sub_const (Real.log 3)).sub (p.loss_limit hi).cesaro
  rw [zero_add, sub_zero] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [p.log_eq n]
  field_simp

end Path
end Collatz.Carry
