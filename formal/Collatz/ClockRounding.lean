import Collatz.ClockLaw

/-!
# Rounding the clock deadline and evaluating the central Gaussian mass
-/

namespace Collatz.Clock

open Filter Topology MeasureTheory ProbabilityTheory

noncomputable def rounded (a b t : ℝ) (N : ℕ) : ℕ :=
  ⌊rate a b * bits N + t * Real.sqrt (bits N)⌋₊

theorem rounded_cutoff {a b : ℝ} (hr : 0 < rate a b) (t : ℝ) :
    Tendsto (cutoff a b (rounded a b t)) atTop (𝓝 t) := by
  have hl : Tendsto (fun N => t - 1 / Real.sqrt (bits N)) atTop (𝓝 t) := by
    simpa using (tendsto_const_nhds (x := t)).sub (div_sqrt_bits 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl
    (tendsto_const_nhds (x := t)) ?_ ?_
  · refine Eventually.of_forall fun N => ?_
    have hs := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (bits_pos N) : (0:ℝ) < bits N)
    rw [cutoff, rounded, le_div_iff₀ hs, sub_mul, div_mul_cancel₀ _ hs.ne']
    linarith only [Nat.lt_floor_add_one (rate a b * bits N + t * Real.sqrt (bits N))]
  · filter_upwards [sqrt_bits_atTop.eventually (eventually_ge_atTop (-t / rate a b))]
      with N hN
    have hb : (0:ℝ) < bits N := Nat.cast_pos.mpr (bits_pos N)
    have hs := Real.sqrt_pos.mpr hb
    have hm : 0 ≤ rate a b * Real.sqrt (bits N) + t := by
      linarith only [(div_le_iff₀ hr).mp hN]
    have hpos : 0 ≤ rate a b * bits N + t * Real.sqrt (bits N) := by
      have hp := mul_nonneg hm hs.le
      rw [add_mul, mul_assoc, Real.mul_self_sqrt hb.le] at hp
      exact hp
    rw [cutoff, rounded, div_le_iff₀ hs]
    linarith only [Nat.floor_le hpos]

theorem gaussian_half {a b : ℝ} (ha : amplitude a b ≠ 0) :
    gaussian a b 0 = 1/2 := by
  let v := (variance a b).toNNReal
  have hv : v ≠ 0 := (Real.toNNReal_pos.mpr (variance_pos ha)).ne'
  let μ := gaussianReal 0 v
  have : NullSingletonClass μ := nullSingletonClass_gaussianReal hv
  have hs : μ.map (fun x => -x) = μ := by
    simpa [μ] using (gaussianReal_map_neg (μ := 0) (v := v))
  have he : μ.real (Set.Ioi 0) = μ.real (Set.Iic 0) := by
    refine Eq.trans ?_ (measureReal_congr Iio_ae_eq_Iic)
    have hm : μ (Set.Ioi 0) = μ (Set.Iio 0) := by
      conv_lhs => rw [← hs, Measure.map_apply (by fun_prop) measurableSet_Ioi]
      congr 1
      ext x
      simp
    simp only [measureReal_def, hm]
  rw [← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic] at he
  change μ.real (Set.Iic 0) = 1/2
  linarith only [he]

end Collatz.Clock
