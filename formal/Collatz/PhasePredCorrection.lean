import Collatz.PhasePredLimit

/-!
# Detecting transient endpoints by one integer comparison

Every transient endpoint has correction factor less than 3^139.
Among periodic endpoints the same inequality, even with the original
sample size replacing the starting integer on the right, holds only
on a negligible part of the sample, uniformly at all deadlines.
-/

namespace Collatz.Phase

open Finset Function Filter Topology Mean Clock
open scoped Classical

private theorem small_periodic {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ k, (count (fun n => shortcut^[k] n ∈ periodicPts shortcut ∧
      SmallCorrection N k n) N : ℝ)/N < ε := by
  obtain ⟨p,hp⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 1/3 by norm_num) (by norm_num)).eventually_lt_const (half_pos he)).exists
  filter_upwards [periodic_list_bound (139+p) (half_pos he),eventually_gt_atTop (0:ℕ)]
    with N hN hn k
  obtain ⟨A,hA,ha⟩ := guess_cover N k p
  let B := N / 3^p
  have hu : (B:ℝ)/N ≤ (1/3:ℝ)^p := by
    rw [div_pow,one_pow,div_le_div_iff₀ (Nat.cast_pos.mpr hn) (by positivity),one_mul]
    exact_mod_cast Nat.div_mul_le_self N (3^p)
  let P := fun n => shortcut^[k] n ∈ periodicPts shortcut ∧ Predicted k A n
  have hc : count (fun n => shortcut^[k] n ∈ periodicPts shortcut ∧ SmallCorrection N k n) N ≤
      count P N + B := by
    have hx : count (fun _ => True) B ≤ B := Collatz.count_le _ _
    refine le_trans (card_le_card ?_) ((card_union_le (anchors P N)
      (anchors (fun _ => True) B)).trans (Nat.add_le_add le_rfl hx))
    intro n hs
    obtain ⟨hl,hr,ht,hh⟩ := mem_anchors.mp hs
    rw [mem_union]
    rcases lt_or_ge N (3^p*n) with h|h
    · exact .inl (mem_anchors.mpr ⟨hl,hr,ht,ha n hl hn h hh⟩)
    exact .inr (mem_anchors.mpr ⟨hl,(Nat.le_div_iff_mul_le (by positivity)).mpr
      (by rw [mul_comm]; exact h),trivial⟩)
  apply (div_le_div_of_nonneg_right (Nat.cast_le.mpr hc) (Nat.cast_nonneg _)).trans_lt
  rw [Nat.cast_add,add_div]
  exact (add_lt_add (hN k A hA) (hu.trans_lt hp)).trans_eq (add_halves ε)

theorem correction_profile {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ k, ∀ U : ℕ → ℕ, (∀ n, 0<n → n≤N → n≤U n ∧ U n≤N) →
    |(count (fun n => SmallCorrection (U n) k n) N : ℝ)/N - transientModel N k| < ε := by
  filter_upwards [small_periodic (half_pos he),transient_profile (half_pos he)]
    with N hN ht k U hU
  let P := fun n => SmallCorrection (U n) k n
  let Q := fun n => shortcut^[k] n ∉ periodicPts shortcut
  let R := fun n => shortcut^[k] n ∈ periodicPts shortcut ∧ SmallCorrection N k n
  have hl : count Q N ≤ count P N :=
    count_mono fun n hn hu h => transient_small_le hn (hU n hn hu).1 h
  have hu : count P N ≤ count Q N + count R N := by
    refine le_trans (count_mono ?_) (count_or_le Q R N)
    intro n hn hu h
    by_cases hp : shortcut^[k] n ∈ periodicPts shortcut
    · exact .inr ⟨hp,Nat.lt_of_lt_of_le h (Nat.mul_le_mul_left _ (hU n hn hu).2)⟩
    exact .inl hp
  have ha := div_le_div_of_nonneg_right ((Nat.cast_le (α := ℝ)).mpr hl) (Nat.cast_nonneg N)
  have hb := div_le_div_of_nonneg_right ((Nat.cast_le (α := ℝ)).mpr hu) (Nat.cast_nonneg N)
  rw [Nat.cast_add,add_div] at hb
  have hc : |(count Q N:ℝ)/N - transientModel N k| < ε/2 := ht k
  have hd : (count R N:ℝ)/N < ε/2 := hN k
  change |(count P N:ℝ)/N - _| < _
  rw [abs_lt]
  constructor <;> linarith only [he,ha,hb,(abs_lt.mp hc).1,(abs_lt.mp hc).2,hd]

theorem correction_late {k : ℕ → ℕ} (hk : Tendsto (cutoff 1 0 k) atTop atTop) :
    Tendsto (fun N => (count (fun n => 2^(k N)*shortcut^[k N] n <
      3^(oddInputs (k N) n+139)*n) N : ℝ)/N) atTop (𝓝 (1-totalMass)) := by
  have hu : Tendsto (fun N => (count (fun n => SmallCorrection n (k N) n) N : ℝ)/N -
      transientModel N (k N)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [correction_profile hε] with N hN
    rw [Real.dist_eq,sub_zero]
    exact hN (k N) id (fun n _ hn => ⟨le_rfl,hn⟩)
  have hh := hu.add (transient_late hk)
  simp only [zero_add,sub_add_cancel] at hh
  exact hh

theorem correction_iff :
    Tendsto (fun N => (count (fun n => 2^(5*bits N)*shortcut^[5*bits N] n <
      3^(oddInputs (5*bits N) n+139)*n) N : ℝ)/N) atTop (𝓝 0) ↔
    ∀ n : ℕ, 0 < n → Ends n := by
  rw [← no_escape_iff,eq_comm,← sub_eq_zero]
  have hh := correction_late linear_late
  exact ⟨fun h => tendsto_nhds_unique hh h,fun h => h ▸ hh⟩

end Collatz.Phase
