import Collatz.MeanApplication
import Collatz.Density

/-!
# The value of the subcritical limit and the conjecture

Positive predecessor density is only used after existence of the
means and the subcritical law have been established.
-/

namespace Collatz.Mean

open Filter Topology

theorem HasDensity.pos {P : ℕ → Prop} {h : ℝ} (hh : HasDensity P h)
    (hp : PositiveLowerDensity P) : 0 < h := by
  obtain ⟨d,N,hd,h⟩ := hp
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd
  apply lt_of_lt_of_le (show (0:ℝ) < 1/d by positivity)
  apply ge_of_tendsto hh
  filter_upwards [eventually_ge_atTop (N+1)] with n hn
  have hp' : 0 < n := by omega
  rw [div_le_div_iff₀ hd' (by positivity), one_mul, mul_comm]
  exact_mod_cast h n (by omega)

theorem HasDensity.one_iff {h : ℝ} (hh : HasDensity Reaches h) :
    h = 1 ↔ Conjecture := by
  constructor
  · intro he n hn
    by_contra hf
    have h' : 0 < 1-h := hh.compl.pos (failure_positive_density hn hf)
    linarith
  · intro hc
    have hzero : HasDensity (fun n => ¬Reaches n) 0 := by
      apply tendsto_const_nhds.congr'
      apply Eventually.of_forall
      intro X
      have hz : anchors (fun n => ¬Reaches n) X = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro n hn
        obtain ⟨hp,_,hf⟩ := mem_anchors.mp hn
        exact hf (hc n hp)
      simp only [count, hz, Finset.card_empty, Nat.cast_zero, zero_div]
    have := tendsto_nhds_unique hh.compl hzero
    linarith

/-- One constant works for every subcritical width sequence. In the
presence of a counterexample the missed fraction has a strictly
positive limit at all these widths. -/
theorem subcritical_coverage :
    ∃ h : ℝ, 0 < h ∧ h ≤ 1 ∧ (h = 1 ↔ Conjecture) ∧ HasDensity Reaches h ∧
      ∀ D : ℕ → ℕ, (∀ X, 1 ≤ D X) →
        Tendsto (fun X => ((D X).log2 : ℝ) / Real.sqrt X.log2) atTop (𝓝 0) →
        Tendsto (fun X => (count (Misses (D X)) X : ℝ)/X) atTop (𝓝 (1-h)) := by
  obtain ⟨h,hI,hh,_,hw⟩ := subcritical_law
  exact ⟨h,hh.pos convergence_positive_density,hI.2,hh.one_iff,hh,hw⟩

end Collatz.Mean
