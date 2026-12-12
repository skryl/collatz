import Collatz.PhaseCross

/-!
# Agreement with an optional extra step
-/

namespace Collatz.Phase

open Finset Filter Topology Clock Mean Function
open scoped Classical

/-- Give only the second start the option of taking one extra step. -/
def adjacent (k l N : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 N ×ˢ Icc 1 N).filter fun p =>
    shortcut^[k] p.1 = shortcut^[l] p.2 ∨ shortcut^[k] p.1 = shortcut^[l+1] p.2

noncomputable def adjacentRate (k l N : ℕ) : ℝ := ((adjacent k l N).card : ℝ)/(N:ℝ)^2

theorem adjacent_split (k l N : ℕ) :
    adjacentRate k l N = matchRate (shortcut^[k]) (shortcut^[l]) N +
                          matchRate (shortcut^[k]) (shortcut^[l+1]) N := by
  have hd : Disjoint (matching (shortcut^[k]) (shortcut^[l]) N)
      (matching (shortcut^[k]) (shortcut^[l+1]) N) := by
    apply disjoint_left.mpr
    intro p hp hq
    obtain ⟨hm,hs⟩ := mem_filter.mp hp
    have h := hs.symm.trans (mem_filter.mp hq).2
    rw [iterate_succ_apply'] at h
    have hu := Bias.iter_pos (mem_Icc.mp (mem_product.mp hm).2).1 l
    generalize shortcut^[l] p.2 = y at h hu
    unfold shortcut at h
    split at h <;> omega
  have he : adjacent k l N =
      matching (shortcut^[k]) (shortcut^[l]) N ∪
      matching (shortcut^[k]) (shortcut^[l+1]) N := by
    ext p
    simp only [adjacent,matching,mem_filter,mem_union,and_or_left]
  rw [adjacentRate,he,card_union_of_disjoint hd,Nat.cast_add,add_div,matchRate,matchRate]

theorem adjacent_limit {k l : ℕ → ℕ}
    (hk : Tendsto (cutoff 1 0 k) atTop atTop) (hl : Tendsto (cutoff 1 0 l) atTop atTop) :
    Tendsto (fun N => adjacentRate (k N) (l N) N) atTop (𝓝 (2*coefficient)) := by
  have hl' : Tendsto (cutoff 1 0 (fun N => l N+1)) atTop atTop := by
    apply tendsto_atTop_mono _ hl
    intro N
    exact div_le_div_of_nonneg_right (sub_le_sub (Nat.cast_le.mpr (Nat.le_succ _)) le_rfl)
      (Real.sqrt_nonneg _)
  simp_rw [adjacent_split, two_mul]
  exact (match_late hk hl).add (match_late hk hl')

theorem adjacent_iff {k l : ℕ → ℕ}
    (hk : Tendsto (cutoff 1 0 k) atTop atTop) (hl : Tendsto (cutoff 1 0 l) atTop atTop) :
    Tendsto (fun N => adjacentRate (k N) (l N) N) atTop (𝓝 1) ↔ Conjecture := by
  rw [← coefficient_iff]
  constructor
  · intro h
    linarith only [tendsto_nhds_unique (adjacent_limit hk hl) h]
  · intro h
    simpa only [h, show (2:ℝ)*(1/2) = 1 by norm_num] using adjacent_limit hk hl

/-- Integer test with no specified terminal value, period or stopping time.
Both paths run for five steps per input bit, then only the second may
take an extra step. -/
theorem adjacent_scan_iff :
    (∀ d K : ℕ, ∃ N ≥ K, d*N^2 < (d+1)*(adjacent (5*bits N) (5*bits N) N).card) ↔
      Conjecture := by
  let P := fun N => adjacentRate (5*bits N) (5*bits N) N
  have test {N : ℕ} (hN : 0 < N) (d : ℕ) :
      d*N^2 < (d+1)*(adjacent (5*bits N) (5*bits N) N).card ↔
        (d:ℝ) < (d+1) * P N := by
    have hp : 0 < (N:ℝ)^2 := pow_pos (Nat.cast_pos.mpr hN) _
    unfold P adjacentRate
    rw [← mul_div_assoc,lt_div_iff₀ hp]
    norm_cast
  have hl : Tendsto P atTop (𝓝 (2*coefficient)) := adjacent_limit linear_late linear_late
  constructor
  · intro hv
    have hle : 2*coefficient ≤ 1 := by
      apply le_of_tendsto hl
      filter_upwards with N
      have hc : (adjacent (5*bits N) (5*bits N) N).card ≤ N^2 := by
        have hsub : adjacent (5*bits N) (5*bits N) N ⊆ Icc 1 N ×ˢ Icc 1 N :=
          filter_subset _ _
        simpa only [Nat.card_Icc, card_product, Nat.add_sub_cancel, pow_two] using
          card_le_card hsub

      exact div_le_one_of_le₀ (by exact_mod_cast hc) (sq_nonneg _)
    rw [← coefficient_iff]
    suffices h : ¬ 2*coefficient < 1 by linarith only [hle,h]
    intro h
    obtain ⟨d,hd⟩ := exists_nat_gt (2*coefficient/(1-2*coefficient))
    have ha : ((d:ℝ)+1)*(2*coefficient) < d := by
      linarith only [(div_lt_iff₀ (sub_pos.mpr h)).mp hd]
    obtain ⟨K,hK⟩ := eventually_atTop.mp
      ((hl.const_mul ((d:ℝ)+1)).eventually_lt_const ha)
    obtain ⟨N,hN,hu⟩ := hv d (K+1)
    exact (hK N (by omega)).not_ge ((test (by omega : 0 < N) d).mp hu).le
  · intro h d K
    have hv : Tendsto P atTop (𝓝 1) := (adjacent_iff linear_late linear_late).mpr h
    obtain ⟨N,hN,hu⟩ := ((eventually_ge_atTop (K+1)).and
      ((hv.const_mul ((d:ℝ)+1)).eventually_const_lt (show (d:ℝ) < (d+1)*1 by linarith))).exists
    exact ⟨N,by omega,(test (by omega : 0 < N) d).mpr hu⟩

end Collatz.Phase
