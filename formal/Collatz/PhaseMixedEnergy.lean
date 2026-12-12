import Collatz.PhaseOrdinaryEnergy
import Collatz.PhaseCross
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Different Collatz clocks on independent samples

The mixed coefficient equals the ordinary one. Ordinary limiting
weight is nondecreasing along the map, so testing shortcut endpoints
against that weight is squeezed between two ordinary observations.
This avoids rearranging a series over hypothetical cycles.
-/

namespace Collatz.Phase

open Finset Filter Topology Clock Mean Function
open scoped Classical

theorem ordinary_mass_step (y : ℕ) : ordinaryMass y ≤ ordinaryMass (collatz y) := by
  have hk : Tendsto (cutoff 1 1 (fun N => 8*bits N + 1)) atTop atTop := by
    apply tendsto_atTop_mono _ ordinary_linear_late
    intro N
    exact div_le_div_of_nonneg_right (sub_le_sub (Nat.cast_le.mpr (Nat.le_succ _)) le_rfl)
      (Real.sqrt_nonneg _)
  apply le_of_tendsto_of_tendsto (ordinary_default_state y) (ordinary_late_state hk _)
  filter_upwards with N
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (count_mono ?_)) (Nat.cast_nonneg _)
  intro n _ _ he
  rw [iterate_succ_apply',he]

private theorem weighted_sample (N : ℕ) (f : ℕ → ℕ) (w : ℕ → ℝ) :
    HasSum (fun y => frequency f N y * w y)
      ((∑ n ∈ Icc 1 N, w (f n)) / N) := by
  let F := fun n y => if f n = y then w (f n) else 0
  have h : HasSum (fun y => ∑ n ∈ Icc 1 N, F n y) (∑ n ∈ Icc 1 N, w (f n)) :=
    hasSum_sum (f:=F) (a:=fun n => w (f n))
      (fun n _ => hasSum_ite_eq' (f n) (w (f n)))
  apply (h.div_const (N:ℝ)).congr_fun
  intro y
  rw [frequency,div_mul_eq_mul_div,count,anchors]
  congr 1
  have hd : ∑ n ∈ Icc 1 N, F n y = ∑ n ∈ Icc 1 N, if f n = y then w y else 0 := by
    apply sum_congr rfl
    intro n _
    by_cases hn : f n = y <;> simp [F, hn]
  rw [hd,← sum_filter,sum_const,nsmul_eq_mul]
  congr 3
  ext n
  simp

private theorem weighted_limit {f : ℕ → ℕ → ℕ} {p : ℕ → ℝ}
    (hf : ∀ y, Tendsto (fun N => frequency (f N) N y) atTop (𝓝 (p y))) :
    Tendsto (fun N => (∑ n ∈ Icc 1 N, ordinaryMass (f N n)) / N) atTop
      (𝓝 (∑' y, p y * ordinaryMass y)) := by
  have hl := tendsto_tsum_of_dominated_convergence
    (f := fun N y => frequency (f N) N y * ordinaryMass y)
    (g := fun y => p y * ordinaryMass y) ordinary_mass_summable
    (fun y => (hf y).mul_const (ordinaryMass y)) (Eventually.of_forall (by
      intro N y
      have h₁ : 0 ≤ frequency (f N) N y := by unfold frequency; positivity
      have h₂ : frequency (f N) N y ≤ 1 :=
        div_le_one_of_le₀ (by exact_mod_cast Collatz.count_le _ _) (by positivity)
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg h₁ (ordinary_mass_nonneg y))]
      exact mul_le_of_le_one_left (ordinary_mass_nonneg y) h₂))
  exact hl.congr (fun N => (weighted_sample N (f N) ordinaryMass).tsum_eq)

private theorem ordinary_mass_mono (n : ℕ) :
    Monotone (fun k => ordinaryMass (collatz^[k] n)) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [iterate_succ_apply']
  exact ordinary_mass_step _

private theorem mixed_odd_bound (k n : ℕ) : oddInputs k n ≤ k := by
  induction k generalizing n with
  | zero => simp [oddInputs]
  | succ k ih =>
    rw [oddInputs]
    have := ih (shortcut n)
    omega

/-- Scalar product of the shortcut and ordinary atomic mass functions. -/
theorem mixed_coefficient : (∑' y, mass y * ordinaryMass y) = ordinaryCoefficient := by
  let k := fun N => 8*bits N
  have ht : Tendsto (cutoff 1 0 k) atTop atTop := by
    apply tendsto_atTop_mono _ linear_late
    intro N
    exact div_le_div_of_nonneg_right (sub_le_sub (Nat.cast_le.mpr
      (by dsimp [k]; omega)) le_rfl) (Real.sqrt_nonneg _)
  have hc : Tendsto (cutoff 1 1 (fun N => 2*k N)) atTop atTop := by
    apply tendsto_atTop_mono _ ordinary_linear_late
    intro N
    exact div_le_div_of_nonneg_right (sub_le_sub (Nat.cast_le.mpr
      (by dsimp [k]; omega)) le_rfl) (Real.sqrt_nonneg _)
  have hm (y : ℕ) : Tendsto (fun N => frequency (shortcut^[k N]) N y)
      atTop (𝓝 (mass y)) := by
    simpa only [mul_one,frequency] using (late_profile ht).state y
  unfold ordinaryCoefficient
  simp_rw [pow_two]
  apply tendsto_nhds_unique (weighted_limit hm)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (weighted_limit ordinary_default_state)
    (weighted_limit (ordinary_late_state hc)) ?_ ?_
  · intro N
    refine div_le_div_of_nonneg_right (sum_le_sum ?_) (Nat.cast_nonneg _)
    intro n _
    rw [← Deadline.exact_time]
    exact ordinary_mass_mono n (Nat.le_add_right _ _)
  · intro N
    refine div_le_div_of_nonneg_right (sum_le_sum ?_) (Nat.cast_nonneg _)
    intro n _
    rw [← Deadline.exact_time]
    exact ordinary_mass_mono n (show k N + oddInputs (k N) n ≤ 2*k N by
      have := mixed_odd_bound (k N) n
      omega)

theorem mixed_hasSum : HasSum (fun y => mass y * ordinaryMass y) ordinaryCoefficient := by
  rw [← mixed_coefficient]
  apply Summable.hasSum
  refine Summable.of_nonneg_of_le
    (fun y => mul_nonneg (mass_nonneg y) (ordinary_mass_nonneg y)) ?_ ordinary_mass_summable
  exact fun y => mul_le_of_le_one_left (ordinary_mass_nonneg y)
    (by simpa using finite_mass_bound {y})

/-- Independent inputs, two different clocks, and arbitrary deadlines. -/
theorem mixed_match_uniform {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ k l,
      |matchRate (shortcut^[k]) (collatz^[l]) N -
        ordinaryCoefficient * admitted N k * ordinaryAdmitted N l| < ε := by
  have h₀ : 0 < ε/3 := by positivity
  filter_upwards [states_uniform h₀, ordinary_states_uniform h₀] with N hN hN' k l
  refine lt_of_le_of_lt (match_approx (f := shortcut^[k]) (N := N) (show 0 ≤ ε/3 by positivity)
    (fun y => (hN k y).le) (fun y => (hN' l y).le) (ordinary_admitted_mem N l)
    ordinary_mass_nonneg ordinary_mass_sum mixed_hasSum.tendsto_sum_nat) ?_
  linarith

end Collatz.Phase
