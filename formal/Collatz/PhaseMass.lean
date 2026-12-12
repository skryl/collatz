import Collatz.PhaseProfile

/-!
# Limiting mass of each shortcut state

A periodic state has weight equal to its basin density divided by its
period. A transient state has weight zero. These weights need not sum
to one for the collision calculation.
-/

namespace Collatz.Phase

open Finset Filter Topology Clock Mean Function

noncomputable def mass (y : ℕ) : ℝ :=
  if hy : 0 < y then (shortcut_targets hy).choose / minimalPeriod shortcut y else 0

noncomputable def coefficient : ℝ := ∑' y, mass y ^ 2

theorem mass_eq_zero {y : ℕ} (hy : y ∉ periodicPts shortcut) : mass y = 0 := by
  simp [mass,minimalPeriod_eq_zero_iff_notMem_periodicPts.mpr hy]

theorem Profile.state {k : ℕ → ℕ} {G : ℝ} (hg : Profile k G) (y : ℕ) :
    Tendsto (fun N => (count (fun n => shortcut^[k N] n = y) N : ℝ)/N)
      atTop (𝓝 (mass y * G)) := by
  by_cases hy : 0 < y
  · by_cases hp : y ∈ periodicPts shortcut
    · rw [mass, dite_eq_left hy,div_mul_eq_mul_div]
      exact hg.cycle hy (Cycle.minimal hp) (shortcut_targets hy).choose_spec.2.1 0
    rw [mass_eq_zero hp,zero_mul]
    exact shortcut_transient hp k
  have hz (N : ℕ) : anchors (fun n => shortcut^[k N] n = y) N = ∅ := by
    ext n
    simp only [mem_anchors,notMem_empty,iff_false]
    exact fun h => hy ((Bias.iter_pos h.1 _).trans_eq h.2.2)
  simp [mass,hy,count,hz]

theorem default_profile : Profile (fun N => 5*bits N) 1 := by
  apply late_profile
  apply threshold_atTop _ rate_lt_five
  refine tendsto_const_nhds.congr fun N => ?_
  simp only [Nat.cast_mul, Nat.cast_ofNat]
  exact (mul_div_cancel_right₀ _ (Nat.cast_pos.mpr (bits_pos N)).ne').symm

theorem mass_main {h : ℝ} (hp : HasDensity Reaches h) : mass 1 = h/2 ∧ mass 2 = h/2 := by
  constructor
  · simpa only [mul_one] using
      tendsto_nhds_unique (default_profile.state 1) (default_profile.one hp 0)
  · simpa only [mul_one] using
      tendsto_nhds_unique (default_profile.state 2) (default_profile.one hp 1)

theorem Profile.truncated {k : ℕ → ℕ} {G : ℝ} (hg : Profile k G) (B : ℕ) :
    Tendsto (fun N => ∑ y ∈ range B, ((count (fun n => shortcut^[k N] n = y) N : ℝ)/N)^2)
      atTop (𝓝 ((∑ y ∈ range B, mass y ^ 2)*G^2)) := by
  rw [sum_mul]
  exact tendsto_finsetSum _ fun y _ => by simpa only [mul_pow] using (hg.state y).pow 2

end Collatz.Phase
