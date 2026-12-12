import Collatz.PhasePeriodic
import Collatz.PhaseMass

/-! # Finite capture after visiting one of finitely many periodic targets -/

namespace Collatz.Phase

open Filter Finset Function Clock

theorem near_finite (B : ℕ) :
    ∃ S : Finset ℕ, Bias.Rare (fun N n =>
      (∃ y : ℕ, 0 < y ∧ y ≤ B ∧ y ∈ periodicPts shortcut ∧ ReachesShortcut y n) ∧
        shortcut^[5*bits N] n ∉ S) := by
  let orbit (y : ℕ) := (range (minimalPeriod shortcut y)).image (fun j => shortcut^[j] y)
  refine ⟨(Icc 1 B).biUnion orbit,?_⟩
  have hk : Tendsto (cutoff 1 0 (fun N => 5*bits N)) atTop atTop := by
    apply threshold_atTop _ rate_lt_five
    refine tendsto_const_nhds.congr fun N => ?_
    simp only [Nat.cast_mul,Nat.cast_ofNat]
    exact (mul_div_cancel_right₀ _ (Nat.cast_pos.mpr (bits_pos N)).ne').symm
  have ht (y : ℕ) (hy : 0 < y) :
      Bias.Rare (fun N n => ReachesShortcut y n ∧ ¬ shortcutVisit y n ≤ 5*bits N) := by
    obtain ⟨_,_,hp,hl,_⟩ := shortcut_targets hy
    apply Bias.Rare.rest hp
    simp only [shortcutVisit_le_iff]
    exact hl.late _ hk
  apply (Bias.Rare.finite B ht).sub
  filter_upwards with N n _ _ h
  obtain ⟨⟨y,hy,hB,hp,hr⟩,hf⟩ := h
  refine ⟨y,hy,hB,hr,fun hv => hf ?_⟩
  apply mem_biUnion.mpr
  refine ⟨y,mem_Icc.mpr ⟨hy,hB⟩,mem_image.mpr ⟨_,mem_range.mpr
    (Nat.mod_lt (5*bits N-shortcutVisit y n) (minimalPeriod_pos_of_mem_periodicPts hp)),?_⟩⟩
  rw [(isPeriodicPt_minimalPeriod shortcut y).iterate_mod_apply,
    ← Nat.sub_add_cancel hv,iterate_add_apply,shortcutVisit_spec hr, Nat.add_sub_cancel]

end Collatz.Phase
