import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.CDF
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# From trigonometric averages to clock distributions

Place the unsuccessful inputs at a fixed point strictly above the tested
threshold. This yields probability measures even when the limiting success
density vanishes. Lévy convergence then gives the one-sided Gaussian limit.
-/

namespace Collatz.Clock

open scoped Classical Topology ENNReal NNReal
open Filter Finset MeasureTheory ProbabilityTheory

noncomputable section

private def sampleLaw (N : ℕ) (x : ℕ → ℝ) : ProbabilityMeasure ℝ :=
  ⟨if N = 0 then Measure.dirac 0 else
    (N : ℝ≥0∞)⁻¹ • ∑ i ∈ range N, Measure.dirac (x i), by
    split
    · infer_instance
    · rename_i hN
      constructor
      rw [Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply]
      simpa using ENNReal.inv_mul_cancel (a := (N : ℝ≥0∞)) (by exact_mod_cast hN)
        (ENNReal.natCast_ne_top N)⟩

private theorem sampleLaw_coe (N : ℕ) (hN : N ≠ 0) (x : ℕ → ℝ) :
    (sampleLaw N x : Measure ℝ) =
      (N : ℝ≥0∞)⁻¹ • ∑ i ∈ range N, Measure.dirac (x i) := by
  exact ite_eq_right hN

private theorem sampleLaw_char (N : ℕ) (hN : N ≠ 0) (x : ℕ → ℝ) (u : ℝ) :
    charFun (sampleLaw N x : Measure ℝ) u =
      (∑ i ∈ range N, Complex.exp (u * (x i : ℂ) * Complex.I)) / (N : ℂ) := by
  rw [sampleLaw_coe N hN, charFun_apply_real]
  rw [integral_smul_measure, integral_finsetSum_measure
    (fun _ _ ↦ integrable_dirac (by simp))]
  simp [Complex.real_smul, div_eq_mul_inv, mul_comm]

private theorem sampleLaw_cdf (N : ℕ) (hN : N ≠ 0) (x : ℕ → ℝ) (t : ℝ) :
    (sampleLaw N x : Measure ℝ).real (Set.Iic t) =
      (∑ i ∈ range N, if x i ≤ t then (1 : ℝ) else 0) / (N : ℝ) := by
  rw [sampleLaw_coe N hN, measureReal_def]
  rw [Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum (by intros; exact measure_ne_top _ _), div_eq_inv_mul]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases hi : x i ≤ t <;> simp [Set.indicator, hi]

private def mixedLaw (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) (y : ℝ) : ProbabilityMeasure ℝ :=
  ⟨ENNReal.ofReal h • μ + ENNReal.ofReal (1 - h) • Measure.dirac y, by
    constructor
    rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
      smul_eq_mul, smul_eq_mul, measure_univ, measure_univ, mul_one, mul_one,
      ← ENNReal.ofReal_add h0 (sub_nonneg.mpr h1)]
    simp⟩

private theorem mixedLaw_coe (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) (y : ℝ) :
    (mixedLaw μ h h0 h1 y : Measure ℝ) =
      ENNReal.ofReal h • μ + ENNReal.ofReal (1 - h) • Measure.dirac y := rfl

private theorem mixedLaw_char (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) (y u : ℝ) :
    charFun (mixedLaw μ h h0 h1 y : Measure ℝ) u =
      h * charFun μ u + (1 - (h : ℂ)) * Complex.exp (u * (y : ℂ) * Complex.I) := by
  have hi : Integrable (fun x : ℝ ↦ Complex.exp (u * (x : ℂ) * Complex.I)) μ :=
    (integrable_const (1 : ℝ)).mono (by fun_prop) (by simp [Complex.norm_exp])
  rw [mixedLaw_coe, charFun_apply_real, charFun_apply_real]
  rw [integral_add_measure (hi.smul_measure ENNReal.ofReal_ne_top)
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal h0, ENNReal.toReal_ofReal (sub_nonneg.mpr h1)]
  simp [Complex.real_smul]

private theorem mixedLaw_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) (y t : ℝ) (ht : t < y) :
    (mixedLaw μ h h0 h1 y : Measure ℝ).real (Set.Iic t) = h * μ.real (Set.Iic t) := by
  simp [mixedLaw, measureReal_def, Set.indicator, not_le.mpr ht,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal h0]

variable (f : ℕ → Prop) [DecidablePred f] (z : ℕ → ℕ → ℝ)

private def cosAvg (u θ : ℝ) (N : ℕ) : ℝ :=
  (∑ i ∈ range N, if f i then Real.cos (θ + u * z N i) else 0) / N

private theorem padded_char (u y : ℝ) (N : ℕ) (hN : N ≠ 0) :
    charFun (sampleLaw N (fun i ↦ if f i then z N i else y) : Measure ℝ) u =
      (cosAvg f z u 0 N : ℂ) + cosAvg f z u (-(Real.pi / 2)) N * Complex.I +
        (1 - (cosAvg f z 0 0 N : ℂ)) * Complex.exp (u * (y : ℂ) * Complex.I) := by
  have pointwise (i : ℕ) :
      Complex.exp (u * ((if f i then z N i else y : ℝ) : ℂ) * Complex.I) =
        ((if f i then Real.cos (0 + u * z N i) else 0 : ℝ) : ℂ) +
        ((if f i then Real.cos (-(Real.pi / 2) + u * z N i) else 0 : ℝ) : ℂ) * Complex.I +
        (1 - ((if f i then Real.cos (0 + 0 * z N i) else 0 : ℝ) : ℂ)) *
          Complex.exp (u * (y : ℂ) * Complex.I) := by
    by_cases hi : f i
    · rw [neg_add_eq_sub, Real.cos_sub_pi_div_two]
      simp [hi, Complex.exp_mul_I]
    · simp [hi]
  rw [sampleLaw_char N hN]
  simp_rw [pointwise, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib,
    ← Complex.ofReal_sum]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  unfold cosAvg
  simp only [Complex.ofReal_div, Complex.ofReal_natCast]
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  field_simp

private theorem normal_char (v : ℝ≥0) (u : ℝ) :
    charFun (gaussianReal 0 v) u = (Real.exp (-((v : ℝ) * u ^ 2) / 2) : ℂ) := by
  rw [charFun_gaussianReal, Complex.ofReal_exp]
  simp [neg_div]

/-- A cosine limit with a free phase gives the Gaussian distribution of successful
clock readings, weighted by the limiting success density. Includes zero density. -/
theorem tendsto_cdf_of_cos {h σ2 : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (hσ : 0 < σ2)
    (hc : ∀ u θ : ℝ, Tendsto (fun N : ℕ ↦
      (∑ n ∈ range N, if f n then Real.cos (θ + u * z N n) else 0) / (N : ℝ))
        atTop (𝓝 (h * Real.cos θ * Real.exp (-(σ2 * u ^ 2) / 2)))) (t : ℝ) :
    Tendsto (fun N : ℕ ↦
      (∑ n ∈ range N, if f n ∧ z N n ≤ t then (1 : ℝ) else 0) / (N : ℝ))
      atTop (𝓝 (h * (gaussianReal 0 ⟨σ2, hσ.le⟩).real (Set.Iic t))) := by
  let v : ℝ≥0 := ⟨σ2, hσ.le⟩
  let y := t + 1
  have ht : t < y := by dsimp [y]; linarith
  let μ : ℕ → ProbabilityMeasure ℝ := fun N ↦
    sampleLaw N (fun i ↦ if f i then z N i else y)
  let ν := mixedLaw (gaussianReal 0 v) h h0 h1 y
  have hμ : Tendsto μ atTop (𝓝 ν) := by
    apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
    intro u
    have hc' (u θ : ℝ) : Tendsto (fun N ↦ (cosAvg f z u θ N : ℂ))
        atTop (𝓝 ((h * Real.cos θ * Real.exp (-(σ2 * u ^ 2) / 2) : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp (hc u θ)
    have hh := ((hc' u 0).add ((hc' u (-(Real.pi / 2))).mul_const Complex.I)).add
      ((tendsto_const_nhds (x := (1 : ℂ)) |>.sub (hc' 0 0)).mul_const
        (Complex.exp (u * (y : ℂ) * Complex.I)))
    change Tendsto _ _ (𝓝 (charFun (mixedLaw (gaussianReal 0 v) h h0 h1 y : Measure ℝ) u))
    rw [mixedLaw_char, normal_char, show (v : ℝ) = σ2 from rfl]
    refine Tendsto.congr' ?_ (by simpa [Real.cos_neg] using hh)
    filter_upwards [eventually_ne_atTop 0] with N hN
    exact (padded_char f z u y N hN).symm
  have hv : v ≠ 0 := ne_of_gt (show 0 < v from hσ)
  have : NullSingletonClass (gaussianReal 0 v) := nullSingletonClass_gaussianReal hv
  have hnull : (ν : Measure ℝ) (frontier (Set.Iic t)) = 0 := by
    have hne := ne_of_gt ht
    simp [ν, mixedLaw, Set.indicator, hne]
  have hmass := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hμ hnull
  have hreal : Tendsto (fun N ↦ (μ N : Measure ℝ).real (Set.Iic t)) atTop
      (𝓝 ((ν : Measure ℝ).real (Set.Iic t))) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hmass
  rw [show (ν : Measure ℝ).real (Set.Iic t) = h * (gaussianReal 0 v).real (Set.Iic t) from
    mixedLaw_cdf _ _ h0 h1 _ _ ht] at hreal
  refine Tendsto.congr' ?_ hreal
  filter_upwards [eventually_ne_atTop 0] with N hN
  dsimp only [μ]
  rw [sampleLaw_cdf N hN]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases hi : f i <;> simp [hi, not_le.mpr ht]


/-- A moving cutoff tending to a finite limit gives the same Gaussian law.
The shift is common to all entries at a given sample size. -/
theorem tendsto_cdf_of_cos_moving {h σ2 : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (hσ : 0 < σ2)
    (hc : ∀ u θ : ℝ, Tendsto (fun N : ℕ ↦
      (∑ n ∈ range N, if f n then Real.cos (θ + u * z N n) else 0) / (N : ℝ))
        atTop (𝓝 (h * Real.cos θ * Real.exp (-(σ2 * u ^ 2) / 2))))
    {T : ℕ → ℝ} {t : ℝ} (ht : Tendsto T atTop (𝓝 t)) :
    Tendsto (fun N : ℕ ↦
      (∑ n ∈ range N, if f n ∧ z N n ≤ T N then (1 : ℝ) else 0) / (N : ℝ))
      atTop (𝓝 (h * (gaussianReal 0 ⟨σ2, hσ.le⟩).real (Set.Iic t))) := by
  let w := fun N n ↦ z N n + (t - T N)
  suffices hs : ∀ u θ : ℝ, Tendsto (cosAvg f w u θ) atTop
      (𝓝 (h * Real.cos θ * Real.exp (-(σ2 * u ^ 2) / 2))) by
    have hw (N n) : w N n ≤ t ↔ z N n ≤ T N := by dsimp [w]; constructor <;> intro <;> linarith
    simpa only [hw] using tendsto_cdf_of_cos f w h0 h1 hσ hs t
  intro u θ
  have hz : Tendsto (fun N ↦ u * (t - T N)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := t) |>.sub ht).const_mul u
  have hc' (φ : ℝ) : Tendsto (cosAvg f z u φ) atTop
      (𝓝 (h * Real.cos φ * Real.exp (-(σ2 * u ^ 2) / 2))) := hc _ _
  have hlim := ((hc' θ).mul ((Real.continuous_cos.tendsto _).comp hz)).sub
    ((hc' (θ - Real.pi / 2)).mul ((Real.continuous_sin.tendsto _).comp hz))
  simp only [Real.cos_zero, Real.sin_zero, mul_one, mul_zero, sub_zero] at hlim
  refine hlim.congr' (Eventually.of_forall fun N ↦ ?_)
  simp only [Function.comp_apply, cosAvg, div_mul_eq_mul_div, ← sub_div, Finset.sum_mul, ← Finset.sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun n _ ↦ ?_
  by_cases hn : f n
  · simp only [hn, ite_true, w]
    rw [show θ - Real.pi / 2 + u * z N n = (θ + u * z N n) - Real.pi / 2 by ring,
      Real.cos_sub_pi_div_two, ← Real.cos_add]
    congr 1
    ring
  · simp [hn]

private theorem cutoff_mono (N : ℕ) {a b : ℝ} (hab : a ≤ b) :
    (∑ n ∈ range N, if f n ∧ z N n ≤ a then (1 : ℝ) else 0) / (N : ℝ) ≤
      (∑ n ∈ range N, if f n ∧ z N n ≤ b then (1 : ℝ) else 0) / (N : ℝ) := by
  refine div_le_div_of_nonneg_right (sum_le_sum fun n _ ↦ ?_) (by positivity)
  by_cases ha : f n ∧ z N n ≤ a
  · have hb := And.intro ha.1 (ha.2.trans hab)
    simp [ha, hb]
  · simp only [ha, ite_false]
    split <;> norm_num

/-- A cutoff above the Gaussian scale captures the full limiting density. -/
theorem tendsto_cdf_of_cos_atTop {h σ2 : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (hσ : 0 < σ2)
    (hc : ∀ u θ : ℝ, Tendsto (fun N : ℕ ↦
      (∑ n ∈ range N, if f n then Real.cos (θ + u * z N n) else 0) / (N : ℝ))
        atTop (𝓝 (h * Real.cos θ * Real.exp (-(σ2 * u ^ 2) / 2))))
    {T : ℕ → ℝ} (ht : Tendsto T atTop atTop) :
    Tendsto (fun N : ℕ ↦
      (∑ n ∈ range N, if f n ∧ z N n ≤ T N then (1 : ℝ) else 0) / (N : ℝ))
      atTop (𝓝 h) := by
  let v : ℝ≥0 := ⟨σ2, hσ.le⟩
  let μ := gaussianReal 0 v
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hh : Tendsto (fun t ↦ h * cdf μ t) atTop (𝓝 h) := by
      simpa using (tendsto_cdf_atTop μ).const_mul h
    obtain ⟨t, hat⟩ := (hh.eventually (lt_mem_nhds ha)).exists
    change a < h * cdf μ t at hat
    rw [cdf_eq_real] at hat
    have hs := tendsto_cdf_of_cos f z h0 h1 hσ hc t
    filter_upwards [ht.eventually (eventually_ge_atTop t), hs.eventually (lt_mem_nhds hat)]
      with N hN hNt
    exact lt_of_lt_of_le hNt (cutoff_mono f z N hN)
  · intro a ha
    have hh : Tendsto (fun N : ℕ ↦ (∑ n ∈ range N, if f n then (1 : ℝ) else 0) / N)
        atTop (𝓝 h) := by simpa using hc 0 0
    filter_upwards [hh.eventually (gt_mem_nhds ha)] with N hN
    refine lt_of_le_of_lt ?_ hN
    refine div_le_div_of_nonneg_right (sum_le_sum fun n _ ↦ ?_) (by positivity)
    by_cases hn : f n
    · simp only [hn, true_and, ite_true]
      split <;> norm_num
    · simp [hn]

/-- A cutoff below the Gaussian scale captures asymptotically zero density. -/
theorem tendsto_cdf_of_cos_atBot {h σ2 : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (hσ : 0 < σ2)
    (hc : ∀ u θ : ℝ, Tendsto (fun N : ℕ ↦
      (∑ n ∈ range N, if f n then Real.cos (θ + u * z N n) else 0) / (N : ℝ))
        atTop (𝓝 (h * Real.cos θ * Real.exp (-(σ2 * u ^ 2) / 2))))
    {T : ℕ → ℝ} (ht : Tendsto T atTop atBot) :
    Tendsto (fun N : ℕ ↦
      (∑ n ∈ range N, if f n ∧ z N n ≤ T N then (1 : ℝ) else 0) / (N : ℝ))
      atTop (𝓝 0) := by
  let v : ℝ≥0 := ⟨σ2, hσ.le⟩
  let μ := gaussianReal 0 v
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun _ ↦ lt_of_lt_of_le ha (by positivity)
  · intro a ha
    have hh : Tendsto (fun t ↦ h * cdf μ t) atBot (𝓝 0) := by
      simpa using (tendsto_cdf_atBot μ).const_mul h
    obtain ⟨t, hta⟩ := (hh.eventually (gt_mem_nhds ha)).exists
    change h * cdf μ t < a at hta
    rw [cdf_eq_real] at hta
    have hs := tendsto_cdf_of_cos f z h0 h1 hσ hc t
    filter_upwards [ht.eventually (eventually_le_atBot t), hs.eventually (gt_mem_nhds hta)]
      with N hN hNt
    exact lt_of_le_of_lt (cutoff_mono f z N hN) hNt

end

end Collatz.Clock
