import Collatz.CarryTypical
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Almost sure minimum cost with prescribed unit marginals

At each length we may use any representative of the sampled unit
modulo `3^(n+1)`. Only an upper bound by a fixed multiple of the
uniform mass of each unit is needed. In particular the samples may
be consistent reductions of one random ternary unit. The first
Borel–Cantelli lemma does not require independence.
-/

namespace Collatz.Carry

open Filter Finset MeasureTheory
open scoped Classical Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℕ}

/-- Each sample is a unit almost surely and the probability of any
one unit class is at most `C` times the uniform probability. -/
def UnitMarginals (μ : Measure Ω) (X : ℕ → Ω → ℕ) (C : ℝ) : Prop :=
  ∀ n : ℕ, (∀ᵐ ω ∂μ, X n ω % 3 ≠ 0) ∧
    ∀ r ∈ unitResidues n, μ {ω | X n ω % 3^(n+1) = r} ≤
      ENNReal.ofReal (C / (2 * 3^n))

/-- Convert a finite count of cheap residues to a probability bound. -/
theorem UnitMarginals.low {C : ℝ} (h : UnitMarginals μ X C) (hC : 0 ≤ C)
    (n : ℕ) (b : ℝ) :
    μ {ω | (minCost n (X n ω) : ℝ) ≤ b} ≤
      ENNReal.ofReal (C * unitFraction n (lowCost n b)) := by
  let E : ℕ → Set Ω := fun r => {ω | X n ω % 3^(n+1) = r}
  have hsub : {ω | (minCost n (X n ω) : ℝ) ≤ b} ≤ᵐ[μ]
      ⋃ r ∈ lowCost n b, E r := by
    filter_upwards [(h n).1] with ω hω
    intro hcost
    refine Set.mem_iUnion₂.mpr ⟨X n ω % 3^(n+1), ?_, rfl⟩
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)), ?_⟩,
      by rwa [minCost_mod]⟩
    rwa [Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by omega))]
  calc
    _ ≤ ∑ r ∈ lowCost n b, μ (E r) :=
      (measure_mono_ae hsub).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ _r ∈ lowCost n b, ENNReal.ofReal (C / (2 * 3^n)) :=
      sum_le_sum fun r hr => (h n).2 r (mem_filter.mp hr).1
    _ = _ := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), sum_const,
        nsmul_eq_mul, unitFraction, unitResidues_card]
      push_cast
      congr 1
      ring

/-- A logarithmic lower error works eventually with probability one.
The coefficient can be taken arbitrarily close to the reciprocal
entropy slope from above. -/
theorem UnitMarginals.ae_lower {C κ p : ℝ} (h : UnitMarginals μ X C) (hC : 0 ≤ C)
    (hκ : 1 < κ) (he : entropy κ = Real.log 3) (hp : 1 < p) :
    ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop,
      κ * n - p * Real.log n / entropySlope κ < (minCost n (X n ω) : ℝ) := by
  let b : ℕ → ℝ := fun n => κ * n - p * Real.log n / entropySlope κ
  let E : ℕ → Set Ω := fun n => {ω | (minCost n (X n ω) : ℝ) ≤ b n}
  have hf : ∀ n : ℕ, 0 < n → μ (E n) ≤ ENNReal.ofReal (C * (1 / (n : ℝ)^p)) := by
    intro n hn
    refine (h.low hC n (b n)).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left ((lowCost_fraction hκ he n (b n)).trans ?_) hC))
    have heq : (b n - κ*n) * entropySlope κ = -(Real.log n * p) := by
      have hs := entropySlope_pos hκ
      unfold b
      field_simp
      ring
    rw [heq, Real.exp_neg, Real.rpow_def_of_pos (by positivity : (0 : ℝ) < n), one_div]
  have hsum : (∑' n : ℕ, μ (E (n+1))) ≠ ⊤ := by
    have hs := (summable_nat_add_iff 1).mpr
      ((Real.summable_one_div_nat_rpow.mpr hp).mul_left C)
    have hle := ENNReal.tsum_le_tsum (fun n : ℕ => hf (n+1) (Nat.succ_pos _))
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs] at hle
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  obtain ⟨N, hN⟩ := eventually_atTop.1 hω
  filter_upwards [eventually_ge_atTop (N+1)] with n hn
  cases n with
  | zero => omega
  | succ n => exact lt_of_not_ge (hN n (by omega))

/-- The minimum average converges almost surely to the entropy root. -/
theorem UnitMarginals.ae_limit {C κ : ℝ} (h : UnitMarginals μ X C) (hC : 0 ≤ C)
    (hκ : 1 < κ) (he : entropy κ = Real.log 3) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (minCost n (X n ω) : ℝ) / n) atTop (𝓝 κ) := by
  have hlog : Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 0) := by
    have hl := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1)).tendsto_div_nhds_zero
    simpa [Function.comp_def] using (hl.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hl : Tendsto (fun n : ℕ => κ - 2 * (Real.log n / n) / entropySlope κ)
      atTop (𝓝 κ) := by
    simpa using (tendsto_const_nhds (x := κ) (f := atTop (α := ℕ))).sub
      ((hlog.const_mul 2).div_const (entropySlope κ))
  have hu : ∀ᵐ ω ∂μ, ∀ n, X n ω % 3 ≠ 0 := ae_all_iff.mpr (fun n => (h n).1)
  filter_upwards [h.ae_lower hC hκ he (by norm_num : (1:ℝ) < 2), hu] with ω hω hunit
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl (worst_limit hκ he) ?_ ?_
  · filter_upwards [hω, eventually_gt_atTop 0] with n hn hn'
    rw [le_div_iff₀ (by positivity : (0:ℝ) < n)]
    have hne : (n:ℝ) ≠ 0 := by positivity
    rw [sub_mul, div_mul_eq_mul_div, mul_assoc, div_mul_cancel₀ _ hne]
    exact hn.le
  · exact Eventually.of_forall fun n =>
      div_le_div_of_nonneg_right
        (by exact_mod_cast minCost_le_of_within (covers_worst n _ (hunit n)))
        (Nat.cast_nonneg _)

/-- In particular, arbitrary samples with uniform finite unit marginals
have this limit. No consistency between levels is needed. -/
theorem ae_minCost_of_uniform [IsProbabilityMeasure μ] {κ : ℝ} (hκ : 1 < κ)
    (he : entropy κ = Real.log 3) (hu : ∀ n, ∀ᵐ ω ∂μ, X n ω % 3 ≠ 0)
    (hm : ∀ n, ∀ r ∈ unitResidues n,
      μ {ω | X n ω % 3^(n+1) = r} = ENNReal.ofReal (1 / (2 * 3^n))) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (minCost n (X n ω) : ℝ) / n) atTop (𝓝 κ) := by
  have h : UnitMarginals μ X 1 := fun n => ⟨hu n, fun r hr => (hm n r hr).le⟩
  exact h.ae_limit zero_le_one hκ he

end Collatz.Carry
