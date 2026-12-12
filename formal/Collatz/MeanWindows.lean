import Collatz.Mean
import Collatz.BlockTail

/-!
# Missed windows at subcritical widths

A failure at the anchor forces a missed window whenever all members
have merged. The exceptions are periodic in the anchor. At a binary
prefix length equal to the sample's floor logarithm, at most two
periods suffice to cover the entire sample.
-/

namespace Collatz.Mean

open Finset Filter Topology
open scoped Classical

private theorem count_two_periods (P : ℕ → Prop) {N X : ℕ}
    (hp : Function.Periodic P N) (hx : X ≤ 2*N) :
    count P X ≤ 2 * count P N := by
  let S := anchors P N
  have hs : anchors P X ⊆ S ∪ S.image (fun n => n+N) := by
    intro n hn
    obtain ⟨hl, hu, he⟩ := mem_anchors.mp hn
    by_cases h : n ≤ N
    · exact mem_union_left _ (mem_anchors.mpr ⟨hl, h, he⟩)
    have hm : P (n-N) := by rw [← hp (n-N), Nat.sub_add_cancel (by omega)]; exact he
    exact mem_union_right _ (mem_image.mpr ⟨n-N, mem_anchors.mpr ⟨by omega, by omega, hm⟩,
      Nat.sub_add_cancel (by omega)⟩)
  rw [two_mul]
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

theorem count_complement (P : ℕ → Prop) (N : ℕ) :
    count P N + count (fun n => ¬ P n) N = N := by
  unfold count anchors
  rw [card_filter_add_card_filter_not, Nat.card_Icc]
  omega

private theorem gap_le_nonmergers {X D : ℕ} (hD : 1 ≤ D) (t : ℕ) :
    |(count (Misses D) X : ℝ)/X - (count Fails X : ℝ)/X| ≤
      (count (fun n => ¬ BalancedMerger t D n) X : ℝ)/X := by
  have hm : count (Misses D) X ≤ count Fails X := by
    apply count_mono
    intro n _ _ h
    simpa using h 0 hD
  have hf : count Fails X ≤ count (Misses D) X + count (fun n => ¬ BalancedMerger t D n) X := by
    apply le_trans _ (count_or_le _ _ _)
    apply count_mono
    intro n _ _ h
    by_cases hmerge : BalancedMerger t D n
    · exact Or.inl ((hmerge.misses_iff hD).mpr h)
    · exact Or.inr hmerge
  rw [abs_of_nonpos (sub_nonpos.mpr
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hm) (Nat.cast_nonneg X))), neg_sub, ← sub_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg X)
  rw [sub_le_iff_le_add', ← Nat.cast_add]
  exact Nat.cast_le.mpr hf

/-- The missed fraction differs from the failure fraction by at most
a constant times the logarithmic width divided by the square root of
the sample's floor logarithm. -/
theorem misses_gap : ∃ K : ℝ, 0 < K ∧ ∀ X ≥ 2, ∀ D ≥ 1,
    Real.sqrt X.log2 * |(count (Misses D) X : ℝ)/X - (count Fails X : ℝ)/X| ≤
      K * (1 + (D.log2 : ℝ)) := by
  obtain ⟨C, hC, htail⟩ := balancedMerger_tail
  refine ⟨2*C, by positivity, ?_⟩
  intro X hx D hd
  let t := X.log2
  let P := BalancedMerger t D
  let Q := fun n => ¬ P n
  have hx' : X ≠ 0 := by omega
  have hlo : (2:ℝ)^t ≤ X := by exact_mod_cast Nat.log2_self_le hx'
  have hhi : X ≤ 2*2^t := by
    rw [← pow_succ']
    exact ((Nat.log2_lt hx').mp (Nat.lt_succ_self t)).le
  have hp : Function.Periodic Q (2^t) := fun n =>
    congrArg Not (balancedMerger_periodic t D n)
  have hcnt : (count Q X : ℝ) ≤ 2 * (count Q (2^t) : ℝ) := by
    exact_mod_cast count_two_periods Q hp hhi
  have hsum : (count P (2^t) : ℝ) + count Q (2^t) = (2:ℝ)^t := by
    exact_mod_cast count_complement P (2^t)
  have he : (count Q (2^t) : ℝ) = (2:ℝ)^t - count P (2^t) := by linarith only [hsum]
  have hgap : |(count (Misses D) X : ℝ)/X - (count Fails X : ℝ)/X| ≤
      2 * (1 - (count P (2^t) : ℝ) / 2^t) := by
    calc
      _ ≤ (count Q X : ℝ)/X := gap_le_nonmergers hd t
      _ ≤ 2 * (count Q (2^t) : ℝ)/X := div_le_div_of_nonneg_right hcnt (Nat.cast_nonneg X)
      _ ≤ 2 * (count Q (2^t) : ℝ)/2^t :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hlo
      _ = _ := by rw [he, mul_div_assoc, sub_div, div_self (by positivity)]
  apply (mul_le_mul_of_nonneg_left hgap (Real.sqrt_nonneg _)).trans
  rw [mul_left_comm, mul_assoc]
  exact mul_le_mul_of_nonneg_left (htail t D) (by norm_num)

private theorem log2_atTop : Tendsto Nat.log2 atTop atTop := by
  refine tendsto_atTop.mpr fun k => ?_
  filter_upwards [eventually_ge_atTop (2^k : ℕ)] with X hX
  exact (Nat.le_log2 ((Nat.two_pow_pos k).trans_le hX).ne').mpr hX

/-- No hypothesis on the existence or value of the failure density is needed. -/
theorem subcritical_gap (D : ℕ → ℕ) (hd : ∀ X, 1 ≤ D X)
    (hs : Tendsto (fun X => ((D X).log2 : ℝ) / Real.sqrt X.log2) atTop (𝓝 0)) :
    Tendsto (fun X => (count (Misses (D X)) X : ℝ)/X - (count Fails X : ℝ)/X)
      atTop (𝓝 0) := by
  obtain ⟨K, _, h⟩ := misses_gap
  have hden : Tendsto (fun X : ℕ => Real.sqrt X.log2) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp log2_atTop)
  have hone : Tendsto (fun X : ℕ => 1 / Real.sqrt X.log2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  have hlim : Tendsto (fun X : ℕ => K * (1 + ((D X).log2 : ℝ)) / Real.sqrt X.log2)
      atTop (𝓝 0) := by
    simpa only [← add_div, ← mul_div_assoc, add_zero, mul_zero] using (hone.add hs).const_mul K
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine squeeze_zero' (Eventually.of_forall fun X => abs_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop (2:ℕ)] with X hX
  have hp : 1 ≤ X.log2 := (Nat.le_log2 (by omega : X ≠ 0)).mpr hX
  have hpos : 0 < Real.sqrt X.log2 := Real.sqrt_pos.mpr (by exact_mod_cast hp)
  apply (le_div_iff₀ hpos).mpr
  rw [mul_comm]
  exact h X hX (D X) (hd X)

end Collatz.Mean
