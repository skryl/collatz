import Collatz.StrongEmpiricalPowers

/-!
# Uniform integrability of errors on a countable label set
-/

namespace Collatz.Barrier.Empirical

open Finset Filter Topology
open scoped Classical

/-- Uniformity for each fixed index upgrades to the sum when a common
    majorant has both pointwise convergence and convergence of totals. -/
theorem uniform_sum {ι : Type} {u : ℕ → ℕ → ℝ} {a : ℕ → ℝ} {e : ℕ → ι → ℕ → ℝ}
    (hu : ∀ N, Summable (u N)) (ha : Summable a)
    (hl : ∀ i, Tendsto (fun N => u N i) atTop (𝓝 (a i)))
    (hs : Tendsto (fun N => ∑' i, u N i) atTop (𝓝 (∑' i, a i)))
    (hlo : ∀ N k i, 0 ≤ e N k i)
    (hhi : ∀ N k i, e N k i ≤ u N i)
    (he : ∀ i : ℕ, ∀ d : ℝ, 0 < d → ∀ᶠ N in atTop, ∀ k, e N k i ≤ d)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ k, (∑' i, e N k i) < ε := by
  obtain ⟨F,hF⟩ := (ha.hasSum.eventually
    (lt_mem_nhds (show (∑' i, a i) - ε/4 < ∑' i, a i by linarith))).exists
  have hf : Tendsto (fun N => ∑ i ∈ F, u N i) atTop (𝓝 (∑ i ∈ F, a i)) :=
    tendsto_finsetSum _ (fun i _ => hl i)
  let d := (ε/2)/(F.card+1:ℝ)
  have hd : 0 < d := by unfold d; positivity
  have hm : ∀ᶠ N in atTop, ∀ i ∈ F, ∀ k, e N k i ≤ d :=
    (eventually_all_finset F).mpr (fun i _ => he i d hd)
  have ht := (hs.sub hf).eventually_lt_const
    (show (∑' i, a i) - ∑ i ∈ F, a i < ε/2 by linarith only [hF,hε])
  filter_upwards [hm,ht] with N hn hn' k
  have hw := Summable.of_nonneg_of_le (hlo N k) (hhi N k) (hu N)
  have hh := ((hu N).sub hw).sum_le_tsum F (fun i _ => sub_nonneg.mpr (hhi N k i))
  rw [sum_sub_distrib, (hu N).tsum_sub hw] at hh
  have hl' : ∑ i ∈ F, e N k i ≤ ε/2 := by
    apply (sum_le_sum (fun i hi => hn i hi k)).trans
    rw [sum_const,nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1)) hd.le).trans_eq
    exact mul_div_cancel₀ _ (by positivity : (F.card+1:ℝ) ≠ 0)
  change (∑' i, u N i) - ∑ i ∈ F, u N i < ε/2 at hn'
  linarith only [hl',hn',hh]

end Collatz.Barrier.Empirical
