import Collatz.CarryGrowth

/-!
# A positive limiting height

Once the height exponent is positive, the whole accumulated loss has a
finite limit. Thus the original multiplicative normalization converges
to a strictly positive constant on the same injective path.
-/

namespace Collatz.Carry.Path

open Filter
open scoped Topology

theorem summable_loss (p : Path) (hi : Function.Injective p.x) {a : ℝ}
    (ha : Tendsto (fun n => (p.total n : ℝ)/n) atTop (𝓝 a))
    (hg : 0 < a * Real.log 2 - Real.log 3) :
    Summable p.loss := by
  obtain ⟨b, hb, hbg⟩ := exists_between hg
  have hsum := summable_geometric_of_lt_one (Real.exp_pos (-b)).le
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hb))
  have hmin : Summable (fun n => min (p.loss n) (Real.exp (-b)^n)) := by
    refine Summable.of_nonneg_of_le ?_ (fun n => min_le_right _ _) hsum
    intro n
    exact le_min (Real.log_nonneg (le_add_of_nonneg_right (by positivity))) (by positivity)
  refine hmin.congr_atTop ?_
  have hl : Tendsto (fun n : ℕ => Real.log (p.x (n+1)) / ↑(n+1 : ℕ))
      atTop (𝓝 (a * Real.log 2 - Real.log 3)) :=
    (p.log_limit hi ha).comp (tendsto_add_atTop_nat 1)
  filter_upwards [hl.eventually (lt_mem_nhds hbg)] with n hn
  apply min_eq_left
  have hx : (0:ℝ) < p.x (n+1) := by exact_mod_cast p.x_pos (n+1)
  have hlow : (n:ℝ) * b ≤ Real.log (p.x (n+1)) := by
    have h := (lt_div_iff₀ (by positivity : (0:ℝ) < ↑(n+1 : ℕ))).mp hn
    push_cast at h
    linarith
  have hex := (Real.le_log_iff_exp_le hx).mp hlow
  unfold loss
  calc
    _ ≤ 1 + 1 / (3 * (p.x (n+1) : ℝ)) - 1 := Real.log_le_sub_one_of_pos (by positivity)
    _ = 1 / (3 * (p.x (n+1) : ℝ)) := by ring
    _ ≤ 1 / Real.exp (n * b) := one_div_le_one_div_of_le (Real.exp_pos _) (by linarith)
    _ = Real.exp (-b) ^ n := by rw [← Real.exp_nat_mul, mul_neg, Real.exp_neg, one_div]

theorem positive_limit (p : Path) (hi : Function.Injective p.x) {a : ℝ}
    (ha : Tendsto (fun n => (p.total n : ℝ)/n) atTop (𝓝 a))
    (hg : 0 < a * Real.log 2 - Real.log 3) :
    ∃ c : ℝ, 0 < c ∧
      Tendsto (fun n => (3:ℝ)^n * p.x n / (2:ℝ)^(p.total n)) atTop (𝓝 c) := by
  have hs := (p.summable_loss hi ha hg).hasSum.tendsto_sum_nat
  have he := Real.continuous_exp.continuousAt.tendsto.comp
    ((tendsto_const_nhds (x := Real.log (p.x 0))).sub hs)
  refine ⟨_, Real.exp_pos _, he.congr ?_⟩
  intro n
  have hx : (0:ℝ) < p.x n := by exact_mod_cast p.x_pos n
  have h : 0 < (3:ℝ)^n * p.x n / (2:ℝ)^(p.total n) := by positivity
  rw [← Real.exp_log h, Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) hx.ne', Real.log_pow, Real.log_pow, p.log_eq n]
  simp only [Function.comp_apply]
  congr 1
  ring

end Collatz.Carry.Path
