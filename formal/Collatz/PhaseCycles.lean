import Collatz.PhaseEnergyLimit
import Collatz.PhasePositive

/-!
# The excess collision probability detects a second cycle

A cycle of length d and visiting density p contributes d squares
of p/d, or p²/d. Each positive cycle has positive visiting density,
so equality at the lower bound is equivalent to absence of every
other positive shortcut cycle.
-/

namespace Collatz.Phase

open Filter Topology Finset Function Clock Mean

theorem mass_nonneg (y : ℕ) : 0 ≤ mass y := by
  have hh := ge_of_tendsto (default_profile.state y)
    (Eventually.of_forall (fun N => by positivity : ∀ N : ℕ, 0 ≤
      (count (fun n => shortcut^[5*bits N] n = y) N : ℝ)/N))
  simpa using hh

theorem mass_pos {y : ℕ} (hy : 0 < y) (ha : y ∈ periodicPts shortcut) :
    0 < mass y := by
  rw [mass,dite_eq_left hy]
  exact div_pos (positive_cycle hy ha (shortcut_targets hy).choose_spec.2.1)
    (Nat.cast_pos.mpr (minimalPeriod_pos_of_mem_periodicPts ha))

theorem finite_mass_bound (S : Finset ℕ) : ∑ y ∈ S, mass y ≤ 1 := by
  have hh := tendsto_finsetSum S (fun y _ => default_profile.state y)
  simp only [mul_one] at hh
  exact le_of_tendsto hh (Eventually.of_forall fun N => mass_sum_le_one _ _ _)

variable {h : ℝ}

private theorem outside_mass {y : ℕ} (hy : 2 < y) (hu : h ≤ 1)
    (hp : HasDensity Reaches h) : mass y ≤ (1-h)/3 := by
  by_cases ha : y ∈ periodicPts shortcut
  · have hd := Cycle.minimal ha
    have ht : 0 < y := by omega
    have hs := (shortcut_targets ht).choose_spec.2.1
    have hb : (shortcut_targets ht).choose ≤ 1-h :=
      le_of_tendsto_of_tendsto hs hp.compl (Eventually.of_forall fun N =>
        div_le_div_of_nonneg_right (Nat.cast_le.mpr
          (count_mono fun n _ _ => other_disjoint hy hd n)) (Nat.cast_nonneg N))
    rw [mass,dite_eq_left ht]
    exact div_le_div₀ (sub_nonneg.mpr hu) hb (by norm_num)
      (by exact_mod_cast other_period hy hd)
  rw [mass_eq_zero ha]
  exact div_nonneg (sub_nonneg.mpr hu) (by norm_num)

private theorem split_energy (hp : HasDensity Reaches h) (n : ℕ) :
    (∑ y ∈ range (3+n), mass y ^ 2) =
      h^2/2 + ∑ y ∈ range n, mass (3+y) ^ 2 := by
  have h₀ : mass 0 = 0 := by simp [mass]
  obtain ⟨h₁,h₂⟩ := mass_main hp
  rw [sum_range_add, sum_range_succ, sum_range_succ, sum_range_one, h₀,h₁,h₂]
  ring

theorem coefficient_upper (hu : h ≤ 1) (hp : HasDensity Reaches h) :
    coefficient ≤ h^2/2 + (1-h)^2/3 := by
  have ha (n : ℕ) : ∑ y ∈ range (3+n), mass y ^ 2 ≤ h^2/2 + (1-h)^2/3 := by
    rw [split_energy hp]
    apply add_le_add le_rfl
    have hb := finite_mass_bound (range (3+n))
    have h₀ : mass 0 = 0 := by simp [mass]
    obtain ⟨h₁,h₂⟩ := mass_main hp
    rw [sum_range_add, sum_range_succ, sum_range_succ, sum_range_one, h₀,h₁,h₂] at hb
    have hs : (∑ y ∈ range n, mass (3+y)) ≤ 1-h := by linarith only [hb]
    calc
      _ ≤ ∑ y ∈ range n, mass (3+y)*((1-h)/3) := by
        refine sum_le_sum fun y _ => ?_
        rw [sq]
        exact mul_le_mul_of_nonneg_left (outside_mass (by omega) hu hp) (mass_nonneg _)
      _ ≤ _ := by
        rw [← sum_mul]
        exact (mul_le_mul_of_nonneg_right hs
          (div_nonneg (sub_nonneg.mpr hu) (by norm_num))).trans_eq (by ring)
  apply le_of_tendsto mass_square_summable.hasSum.tendsto_sum_nat
  filter_upwards [eventually_ge_atTop (3:ℕ)] with n hn
  simpa only [Nat.add_sub_of_le hn] using ha (n-3)

theorem coefficient_lower (hp : HasDensity Reaches h) : h^2/2 ≤ coefficient := by
  have hh := mass_square_summable.sum_le_tsum (range (3+0))
    (fun _ _ => sq_nonneg _)
  rw [split_energy hp 0,range_zero,sum_empty,add_zero] at hh
  exact hh

theorem cycles_iff (hp : HasDensity Reaches h) :
    coefficient = h^2/2 ↔ ∀ y : ℕ, 2 < y → y ∉ periodicPts shortcut := by
  constructor
  · intro he y hy ha
    have hh := mass_square_summable.sum_le_tsum {1,2,y}
      (fun _ _ => sq_nonneg _)
    have h₁ : 1 ∉ ({2,y} : Finset ℕ) := by simp; omega
    have h₂ : 2 ∉ ({y} : Finset ℕ) := by simp; omega
    rw [sum_insert h₁,sum_insert h₂,sum_singleton,(mass_main hp).1,(mass_main hp).2] at hh
    change _ ≤ coefficient at hh
    rw [he] at hh
    linarith only [hh,sq_pos_of_pos (mass_pos (by omega) ha)]
  · intro hn
    apply le_antisymm _ (coefficient_lower hp)
    apply le_of_tendsto mass_square_summable.hasSum.tendsto_sum_nat
    filter_upwards [eventually_ge_atTop (3:ℕ)] with n hn'
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn'
    rw [split_energy hp,sum_eq_zero (fun y _ => by rw [mass_eq_zero (hn _ (by omega))]; norm_num)]
    exact le_of_eq (add_zero _)

end Collatz.Phase
