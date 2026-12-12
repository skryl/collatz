import Collatz.HarmonicComponent
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Averages over the full component distribution

The empirical masses of the least representatives converge pointwise
to the component densities. Their common mass with the limiting law
therefore tends to one. This controls all bounded tests simultaneously.
-/

namespace Collatz.Harmonic

open Finset Filter Topology Collatz.Passage

private noncomputable def freq (A z : ℕ) : ℝ :=
  avg A (fun n => if Branch.least n = z then 1 else 0)

private theorem freq_nonneg (A z : ℕ) : 0 ≤ freq A z := by
  unfold freq avg
  refine div_nonneg (sum_nonneg fun n _ => ?_) (Nat.cast_nonneg A)
  split <;> norm_num

private theorem freq_limit (z : ℕ) {b : ℝ}
    (hd : Mean.HasDensity (Branch.Component z) b) :
    Tendsto (fun A => freq A z) atTop (𝓝 b) := by
  let c : ℝ := if Branch.least 0 = z then 1 else 0
  have h := ((Mean.density_iff _ _).mp hd).add (tendsto_natCast_atTop_atTop.const_div_atTop c)
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℕ)] with A hA
  unfold freq avg
  have h₀ : (∑ n ∈ range A, if 0 = n then c else 0) = c := by
    rw [sum_ite_eq]
    simp [show 0 < A by omega]
  rw [← add_div, ← h₀, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro n _
  rcases n with _ | n
  · simp [Mean.flag, c]
  · simp [Mean.flag, Branch.Component]

private theorem freq_test (A : ℕ) (b : ℕ → ℝ) :
    HasSum (fun z => freq A z * b z) (avg A (fun n => b (Branch.least n))) := by
  let g : ℕ → ℕ → ℝ := fun n z => if Branch.least n = z then b (Branch.least n) else 0
  have h : HasSum (fun z => ∑ n ∈ range A, g n z)
      (∑ n ∈ range A, b (Branch.least n)) :=
    hasSum_sum (f := g) (a := fun n => b (Branch.least n))
      (fun n _ => hasSum_ite_eq' (Branch.least n) (b (Branch.least n)))
  apply (h.div_const (A:ℝ)).congr_fun
  intro z
  unfold freq avg
  rw [div_mul_eq_mul_div, sum_mul]
  congr 1
  refine sum_congr rfl fun n _ => ?_
  by_cases hn : Branch.least n = z <;> simp [g,hn]

private theorem freq_mass (A : ℕ) (ha : 0 < A) : HasSum (freq A) 1 := by
  have hp : (A:ℝ) ≠ 0 := by positivity
  simpa [avg, hp] using freq_test A (fun _ => 1)

/-- Absolute convergence of component averages for a bounded test. -/
theorem component_summable {a : ℕ → ℝ} (hs : HasSum a 1)
    (hd : ∀ z, Mean.HasDensity (Branch.Component z) (a z))
    (b : ℕ → ℝ) (hb : ∀ z, |b z| ≤ 1) :
    Summable (fun z => a z * b z) := by
  apply hs.summable.of_norm_bounded
  intro z
  have hz : 0 ≤ a z := ge_of_tendsto (freq_limit z (hd z))
    (Eventually.of_forall fun A => freq_nonneg A z)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hz]
  exact (mul_le_mul_of_nonneg_left (hb z) hz).trans_eq (mul_one _)

/-- Uniform comparison for all real tests on the set of components. -/
theorem uniform_components {a : ℕ → ℝ} (hs : HasSum a 1)
    (hd : ∀ z, Mean.HasDensity (Branch.Component z) (a z)) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ A : ℕ in atTop, ∀ b : ℕ → ℝ, (∀ z, |b z| ≤ 1) →
      |avg A (fun n => b (Branch.least n)) - ∑' z, a z * b z| ≤ ε := by
  let common := fun A z => min (freq A z) (a z)
  have hdom (A z : ℕ) : ‖common A z‖ ≤ a z := by
    have hz : 0 ≤ a z := ge_of_tendsto (freq_limit z (hd z))
      (Eventually.of_forall fun n => freq_nonneg n z)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (freq_nonneg A z) hz)]
    exact min_le_right _ _
  have hcommon : Tendsto (fun A => ∑' z, common A z) atTop (𝓝 1) := by
    have hpoint (z : ℕ) : Tendsto (fun A => common A z) atTop (𝓝 (a z)) := by
      simpa only [common, min_self] using
        (freq_limit z (hd z)).min (tendsto_const_nhds (x := a z))
    have ht := tendsto_tsum_of_dominated_convergence (f := common) (g := a) hs.summable
      hpoint (Eventually.of_forall hdom)
    rw [hs.tsum_eq] at ht
    exact ht
  filter_upwards [eventually_ge_atTop (1:ℕ),
    hcommon.eventually (lt_mem_nhds (show 1 - ε/2 < 1 by linarith))] with A hA hu
  intro b hb
  have hsum := ((freq_mass A hA).add hs).sub
    ((hs.summable.of_norm_bounded (hdom A)).hasSum.mul_left 2)
  have htest := (freq_test A b).sub (component_summable hs hd b hb).hasSum
  have hpoint (z : ℕ) :
      |freq A z * b z - a z * b z| ≤ freq A z + a z - 2 * common A z := by
    rw [← sub_mul, abs_mul]
    refine (mul_le_mul_of_nonneg_left (hb z) (abs_nonneg _)).trans ?_
    rw [mul_one]
    rcases le_total (freq A z) (a z) with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), show common A z = freq A z from min_eq_left h]
      exact le_of_eq (by ring)
    rw [abs_of_nonneg (sub_nonneg.mpr h), show common A z = a z from min_eq_right h]
    exact le_of_eq (by ring)
  have hu' : 1 + 1 - 2 * (∑' z, common A z) ≤ ε := by linarith only [hu]
  apply le_trans _ hu'
  rw [abs_le]
  exact ⟨hasSum_le (fun z => (abs_le.mp (hpoint z)).1) hsum.neg htest,
    hasSum_le (fun z => (abs_le.mp (hpoint z)).2) htest hsum⟩

theorem mixture {a : ℕ → ℝ} (hs : HasSum a 1)
    (hd : ∀ z, Mean.HasDensity (Branch.Component z) (a z)) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ A : ℕ in atTop, ∀ m : ℕ,
      |Passage.avg A (rep m) - ∑' z, a z * f m z| ≤ ε := by
  filter_upwards [uniform_components hs hd ε he] with A hA
  exact fun m => hA (f m) (f_bound m)

end Collatz.Harmonic
