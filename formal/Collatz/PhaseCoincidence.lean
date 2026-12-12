import Collatz.PhaseCoincidenceCut
import Collatz.PhaseCoincidenceAtom

/-!
# Uniform one-start coincidence law

At arbitrary deadlines the contribution of exact time matching must
be subtracted. The remaining probability follows the minimum of the two
clock curves. The error tends to zero uniformly in both deadlines.
-/

namespace Collatz.Phase

open Finset Function Filter Topology Mean Branch Clock
open scoped Classical

private theorem skew_atom (y : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ k l,
    |(count (fun n => Skew k l n ∧ shortcut^[k] n = y) N : ℝ)/N -
      diagonalMass y * pairAdmitted N k l| < ε := by
  filter_upwards [periodic_atom y (half_pos he), paired_states_uniform (half_pos he)]
    with N hA hF k l
  refine (abs_sub_le _ (frequency (paired k l) N (Nat.pair y y)) _).trans_lt ?_
  exact (add_lt_add ((skew_atom_error N k l y).trans_lt (hA k l))
    (hF k l _)).trans_eq (add_halves ε)

private theorem skew_truncated (B : ℕ) (hB : 0 < B) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ k l,
    |(count (fun n => Skew k l n ∧ shortcut^[k] n < B) N : ℝ)/N -
      (∑ y ∈ range B, diagonalMass y) * pairAdmitted N k l| < ε := by
  have ht : ∀ᶠ N : ℕ in atTop, ∀ y ∈ range B, ∀ k l,
      |(count (fun n => Skew k l n ∧ shortcut^[k] n = y) N : ℝ)/N -
      diagonalMass y * pairAdmitted N k l| < ε/B :=
    (eventually_all_finset _).mpr fun y _ => skew_atom y (by positivity)
  filter_upwards [ht] with N hN k l
  rw [skew_sum,sum_mul,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans_lt
  apply lt_of_lt_of_eq (sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hB.ne')
    (fun y hy => hN y hy k l))
  rw [sum_const, card_range, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_pos.mpr hB).ne']

theorem skew_uniform {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ k l, |skewRate N k l -
      diagonalCoefficient * pairAdmitted N k l| < ε := by
  obtain ⟨A,hA⟩ := skew_tail (by positivity : 0 < ε/3)
  have hu : Tendsto (fun B => ∑ y ∈ range B, diagonalMass y) atTop
      (𝓝 diagonalCoefficient) := diagonal_summable.hasSum.tendsto_sum_nat
  obtain ⟨B,⟨hB,hAB⟩,hM⟩ := (((eventually_gt_atTop 0).and
    (eventually_ge_atTop A)).and (Metric.tendsto_nhds.mp hu _ (by positivity : 0 < ε/3))).exists
  rw [Real.dist_eq] at hM
  filter_upwards [hA B hAB,skew_truncated B hB (by positivity : 0 < ε/3)]
    with N hN hT k l
  have hD : |(∑ y ∈ range B, diagonalMass y) * pairAdmitted N k l -
      diagonalCoefficient * pairAdmitted N k l| < ε/3 := by
    rw [← sub_mul,abs_mul,abs_of_nonneg (pair_admitted_mem N k l).1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (pair_admitted_mem N k l).2).trans_lt hM
  have hx := abs_lt.mp (hN k l)
  have hy := abs_lt.mp (hT k l)
  have hz := abs_lt.mp hD
  rw [abs_lt]
  constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2,hz.1,hz.2]

theorem same_uniform {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ k l, |sameRate N k l -
      (indexRate N k l + diagonalCoefficient * pairAdmitted N k l)| < ε := by
  filter_upwards [skew_uniform he] with N hN k l
  rw [same_split,add_sub_add_left_eq_sub]
  exact hN k l

theorem skew_late {k l : ℕ → ℕ} (hk : Tendsto (cutoff 1 0 k) atTop atTop)
    (hl : Tendsto (cutoff 1 1 l) atTop atTop) :
    Tendsto (fun N => skewRate N (k N) (l N)) atTop (𝓝 diagonalCoefficient) := by
  have hg : Tendsto (fun N => pairAdmitted N (k N) (l N)) atTop (𝓝 1) :=
    same_limit k l hk hl
  have hh : Tendsto (fun N => skewRate N (k N) (l N) -
      diagonalCoefficient * pairAdmitted N (k N) (l N)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [skew_uniform hε] with N hN
    rw [Real.dist_eq,sub_zero]
    exact hN _ _
  simpa only [zero_add,mul_one,sub_add_cancel] using hh.add (hg.const_mul diagonalCoefficient)

theorem same_late {k l : ℕ → ℕ} (hk : Tendsto (cutoff 1 0 k) atTop atTop)
    (hl : Tendsto (cutoff 1 1 l) atTop atTop)
    (hh : ∀ᶠ N in atTop, l N < k N ∨ 2*k N < l N) :
    Tendsto (fun N => sameRate N (k N) (l N)) atTop (𝓝 diagonalCoefficient) := by
  refine (skew_late hk hl).congr' ?_
  filter_upwards [hh] with N hN using (same_unaligned hN N).symm

end Collatz.Phase
