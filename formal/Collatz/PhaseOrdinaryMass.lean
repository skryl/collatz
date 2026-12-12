import Collatz.PhaseCompare
import Collatz.PhaseTimed
import Collatz.PhaseCap
import Collatz.ClockUniform

/-!
# Ordinary-map occupation weights

For a positive periodic state this is its visiting density divided
by the least period. All other atoms have zero limiting weight.
-/

namespace Collatz.Phase

open Finset Filter Topology Clock Mean Function

noncomputable def ordinaryMass (y : ℕ) : ℝ :=
  if 0 < y then (target_density y).choose / minimalPeriod collatz y else 0

noncomputable def ordinaryCoefficient : ℝ := ∑' y, ordinaryMass y ^ 2

theorem ordinary_mass_nonneg (y : ℕ) : 0 ≤ ordinaryMass y := by
  unfold ordinaryMass
  split
  · exact div_nonneg (target_density y).choose_spec.1.1 (Nat.cast_nonneg _)
  · exact le_rfl

theorem ordinary_mass_eq_zero {y : ℕ} (hy : y ∉ periodicPts collatz) :
    ordinaryMass y = 0 := by
  simp [ordinaryMass,minimalPeriod_eq_zero_iff_notMem_periodicPts.mpr hy]

theorem ordinary_frequency_zero (k N : ℕ) : frequency (collatz^[k]) N 0 = 0 := by
  have hp (n : ℕ) (h : 0 < n) : 0 < collatz^[k] n := by
    induction k generalizing n with
    | zero => exact h
    | succ k ih =>
      rw [iterate_succ_apply]
      apply ih
      unfold collatz
      split <;> omega
  have he : anchors (fun n => collatz^[k] n = 0) N = ∅ := by
    ext n
    simp only [mem_anchors,notMem_empty,iff_false]
    exact fun h => (hp n h.1).ne' h.2.2
  simp [frequency,count,he]

theorem ordinary_late_state {k : ℕ → ℕ} (hk : Tendsto (cutoff 1 1 k) atTop atTop)
    (y : ℕ) : Tendsto (fun N => frequency (collatz^[k N]) N y) atTop (𝓝 (ordinaryMass y)) := by
  by_cases hy : 0 < y
  · by_cases hp : y ∈ periodicPts collatz
    · rw [ordinaryMass,ite_eq_left hy]
      exact ordinary_cycle hy (Cycle.minimal hp) (target_density y).choose_spec.2 hk (fun _ => 0)
    rw [ordinary_mass_eq_zero hp]
    exact ordinary_transient hp k
  simp [Nat.eq_zero_of_not_pos hy,ordinary_frequency_zero,ordinaryMass]

theorem ordinary_linear_late : Tendsto (cutoff 1 1 (fun N => 8*bits N)) atTop atTop := by
  apply threshold_atTop _ rate_lt_eight
  refine tendsto_const_nhds.congr fun N => ?_
  simp only [Nat.cast_mul,Nat.cast_ofNat]
  exact (mul_div_cancel_right₀ _ (Nat.cast_pos.mpr (bits_pos N)).ne').symm

theorem ordinary_default_state (y : ℕ) :
    Tendsto (fun N => frequency (collatz^[8*bits N]) N y) atTop (𝓝 (ordinaryMass y)) :=
  ordinary_late_state ordinary_linear_late y

theorem ordinary_mass_sum (s : Finset ℕ) : ∑ y ∈ s, ordinaryMass y ≤ 1 :=
  le_of_tendsto' (tendsto_finsetSum s (fun y _ => ordinary_default_state y))
    (fun _ => frequency_sum _ _ _)

theorem ordinary_mass_summable : Summable ordinaryMass :=
  summable_of_sum_range_le ordinary_mass_nonneg (fun n => ordinary_mass_sum (range n))

theorem ordinary_mass_square_summable : Summable (fun y => ordinaryMass y ^ 2) := by
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) ?_ ordinary_mass_summable
  intro y
  rw [pow_two]
  exact mul_le_of_le_one_right (ordinary_mass_nonneg y) (by
    simpa using ordinary_mass_sum {y})

end Collatz.Phase
