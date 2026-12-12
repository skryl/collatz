import Collatz.ForcedBlocks
import Collatz.CarryClocks

/-!
# The logarithmic length and number of odd inputs forced in every interval
-/

namespace Collatz.Carry.Forced

open Finset Function Filter Topology
open scoped Classical

private theorem choose_rank {κ u β : ℝ} (hκ : 1 < κ) (he : entropy κ = Real.log 3)
    (hlim : u*(κ*Real.log 2-Real.log 3) + β < 1) :
    ∃ r : ℕ, 0 < r ∧ 1 < scale r (worst r) ∧ κ*r ≤ worst r ∧
      (u/r)*Real.log (scale r (worst r)) + β < 1 := by
  have hf := ((((worst_limit hκ he).mul_const (Real.log 2)).sub_const (Real.log 3)).const_mul u).add_const β
  obtain ⟨r,hr,h⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (hf.eventually (gt_mem_nhds hlim))).exists
  have hr₀ : (0:ℝ) < r := by exact_mod_cast hr
  have hx := worst_strict hr hκ he
  have hL : Real.log (scale r (worst r)) =
      ((worst r:ℝ)/r * Real.log 2-Real.log 3)*r := by
    rw [scale, Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    field_simp
  refine ⟨r,hr,?_,((lt_div_iff₀ hr₀).mp hx).le,?_⟩
  · apply (Real.log_pos_iff (scale_pos _ _).le).mp
    rw [hL]
    exact mul_pos (growth_pos hκ he hx.le) hr₀
  · rw [hL, ← mul_assoc, mul_right_comm, div_mul_cancel₀ _ hr₀.ne']
    exact h

private theorem fit {a C q β : ℝ} (ha : 1 < a) (hc : 1 ≤ C)
    (hq : 0 < q) (hβ : 0 ≤ β) (he : q*Real.log a+β < 1) (M : ℕ) :
    ∀ᶠ D : ℕ in atTop, ∃ k : ℕ, q*Real.log D < k ∧
      (C+↑(M+⌊(D:ℝ)^β⌋₊))*a^k ≤ D := by
  have ha₀ : 0 < a := zero_lt_one.trans ha
  have hC : 0 < C := zero_lt_one.trans_le hc
  have hz : 0 < 1-(q*Real.log a+β) := by linarith
  filter_upwards [Tree.log_top.eventually (eventually_ge_atTop
    ((Real.log (C+M+1) + Real.log a)/(1-(q*Real.log a+β)))),eventually_ge_atTop 1]
    with D hD hd
  have hd₀ : (1:ℝ) ≤ D := by exact_mod_cast hd
  have hpos : (0:ℝ) < D := zero_lt_one.trans_le hd₀
  have hp := Real.one_le_rpow hd₀ hβ
  let k := ⌊q*Real.log D⌋₊+1
  have hk : (k:ℝ) ≤ q*Real.log D + 1 := by
    unfold k
    push_cast
    exact add_le_add_left (Nat.floor_le (mul_nonneg hq.le (Real.log_natCast_nonneg D))) _
  refine ⟨k,by unfold k; push_cast; exact Nat.lt_floor_add_one _,?_⟩
  have hb : C+↑(M+⌊(D:ℝ)^β⌋₊) ≤ (C+M+1)*(D:ℝ)^β := by
    push_cast
    have hh := Nat.floor_le (Real.rpow_nonneg hpos.le β)
    have hg := mul_le_mul_of_nonneg_left hp (show 0 ≤ C+M by positivity)
    linarith
  apply (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ a^k)).trans
  apply (Real.log_le_log_iff (by positivity) hpos).mp
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_rpow hpos, Real.log_pow]
  have hD' := (div_le_iff₀ hz).mp hD
  linarith only [hD',mul_le_mul_of_nonneg_right hk (Real.log_pos ha).le]

/-- The two clocks are fixed before the location is chosen. The target
interval can grow like any power in the displayed range. -/
theorem all_windows {κ u β : ℝ} (hκ : 1 < κ) (he : entropy κ = Real.log 3)
    (hu : 0 < u) (hβ : 0 ≤ β) (hlim : u*(κ*Real.log 2-Real.log 3)+β < 1) (M : ℕ) :
    ∀ᶠ D : ℕ in atTop, ∃ t j : ℕ, u*Real.log D < j ∧ κ*j ≤ t ∧
      ∀ n : ℕ, ∃ z : ℕ, 5 ≤ z ∧ Contains n D t j z (M+⌊(D:ℝ)^β⌋₊) := by
  obtain ⟨r,hr,ha,hs,hf⟩ := choose_rank hκ he hlim
  obtain ⟨C,hC,hp⟩ := patch (covers_worst r) ha
  have hr₀ : (0:ℝ) < r := by exact_mod_cast hr
  filter_upwards [fit ha hC (div_pos hu hr₀) hβ hf M] with D hd
  obtain ⟨k,hk,hD⟩ := hd
  refine ⟨worst r*k,r*k,?_,?_,hp _ _ _ hD⟩
  · push_cast
    rw [div_mul_eq_mul_div] at hk
    rw [mul_comm (r:ℝ)]
    exact (div_lt_iff₀ hr₀).mp hk
  · push_cast
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg k)

/-- All three times use the same pair of integers, and work uniformly
over positions, even with a prescribed fixed number of target sites. -/
theorem explicit_windows (M : ℕ) :
    ∀ᶠ D : ℕ in atTop, ∃ t j : ℕ,
      41.677647*Real.log D < t ∧ 25.385428*Real.log D < j ∧
      67.063075*Real.log D < (t:ℝ)+j ∧
      ∀ n : ℕ, ∃ z : ℕ, 5 ≤ z ∧ Contains n D t j z M := by
  obtain ⟨κ,hκ,_,he,_,_,_⟩ := worst_endpoint
  have hκ₁ : 1 < κ := by linarith
  obtain ⟨hl,hh⟩ := root_bounds hκ₁ he
  have h : 25.385428345*(κ*Real.log 2-Real.log 3)+(0:ℝ) < 1 := by
    have hi := mul_lt_mul_of_pos_left Real.log_two_lt_d9
      (show 0 < κ by linarith)
    linarith only [hi,hh,Real.log_three_gt_d9]
  filter_upwards [all_windows hκ₁ he (by norm_num) le_rfl h M] with D hd
  obtain ⟨t,j,hj,ht,hp⟩ := hd
  have hz := Real.log_natCast_nonneg D
  have ha : 41.677647*Real.log D < (t:ℝ) := by
    have hj' := mul_lt_mul_of_pos_left hj (show 0 < κ by linarith)
    linarith only [ht,hj',mul_le_mul_of_nonneg_right hl.le hz,hz]
  have hb : 25.385428*Real.log D < (j:ℝ) := by linarith only [hj,hz]
  refine ⟨t,j,ha,hb,by linarith only [ha,hb],?_⟩
  intro n
  obtain ⟨z,hz',hw⟩ := hp n
  exact ⟨z,hz',fun y hy hy' hu => hw y hy (by omega) hu⟩

end Collatz.Carry.Forced
