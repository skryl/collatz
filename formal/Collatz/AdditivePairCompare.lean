import Collatz.AdditivePairDeadline

/-!
# An integer criterion on a positive fraction of sums
-/

namespace Collatz.Additive

open Finset Filter Topology Mean Passage
open scoped Classical

/-- Count the sums with fewer mixed pairs than the reciprocal threshold.
The comparison has no division by zero, including for k = 0. -/
def fewPairs (d N : ℕ) : ℕ :=
  ((range N).filter fun k => d * missedPairs k < k+1).card

theorem fewPairs_compare (k d : ℕ) :
    d * missedPairs k < k+1 ↔ (d:ℝ)*pairTest k < 1 := by
  unfold pairTest
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul]
  exact_mod_cast Iff.rfl

private theorem fewPairs_le (N d : ℕ) {c : ℝ}
    (hd : 1 < (d:ℝ)*(c/2)) :
    (fewPairs d N:ℝ) / N * (c/2) ≤ avg N (fun k => |pairTest k-c|) := by
  rw [div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  unfold fewPairs
  rw [← nsmul_eq_mul,← sum_const]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (filter_subset (fun k => d*missedPairs k < k+1) (range N))
    (fun k _ _ => abs_nonneg (pairTest k-c)))
  apply sum_le_sum
  intro k hk
  have h := (fewPairs_compare k d).mp (mem_filter.mp hk).2
  have hu := lt_of_mul_lt_mul_left (h.trans hd) (Nat.cast_nonneg _)
  linarith only [hu,neg_le_abs (pairTest k-c)]

private theorem manyPairs_le (N d : ℕ) :
    ((N:ℝ) - fewPairs d N) / N ≤ d * avg N (fun k => |pairTest k-0|) := by
  have hcard : (N:ℝ) - fewPairs d N =
      (((range N).filter fun k => ¬d * missedPairs k < k+1).card:ℝ) := by
    rw [sub_eq_iff_eq_add']
    unfold fewPairs
    exact_mod_cast (by rw [card_filter_add_card_filter_not,card_range] :
      N = ((range N).filter fun k => d * missedPairs k < k+1).card +
          ((range N).filter fun k => ¬d * missedPairs k < k+1).card)
  unfold avg
  rw [hcard,← mul_div_assoc,mul_sum]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [← mul_one (↑(Finset.card _) : ℝ),← nsmul_eq_mul,← sum_const]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (filter_subset (fun k => ¬d*missedPairs k < k+1) (range N))
    (fun k _ _ => show 0 ≤ (d:ℝ)*|pairTest k-0| by positivity))
  refine sum_le_sum fun k hk => ?_
  have hk' := not_lt.mp (mt (fewPairs_compare k d).mpr (mem_filter.mp hk).2)
  rw [sub_zero]
  exact hk'.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _))

theorem fewPairs_dichotomy :
    (Conjecture → ∀ d, Tendsto (fun N => (fewPairs d N:ℝ)/N) atTop (𝓝 1)) ∧
    (¬Conjecture → ∃ d, Tendsto (fun N => (fewPairs d N:ℝ)/N) atTop (𝓝 0)) := by
  obtain ⟨h,hp,_,he,hd,_⟩ := subcritical_coverage
  have ht := pairTest_limit hd
  constructor
  · intro hc d
    rw [he.mpr hc,sub_self,mul_zero] at ht
    have hl := ht.const_mul (d:ℝ)
    rw [mul_zero] at hl
    have ha : Tendsto (fun N : ℕ => ((N:ℝ)-fewPairs d N)/N) atTop (𝓝 0) := by
      refine squeeze_zero (fun N => ?_) (fun N => manyPairs_le N d) hl
      apply div_nonneg _ (Nat.cast_nonneg _)
      apply sub_nonneg.mpr
      exact Nat.cast_le.mpr (by simpa only [card_range,fewPairs] using
        (card_filter_le (range N) fun k => d * missedPairs k < k+1))
    have hb := ha.const_sub 1
    rw [sub_zero] at hb
    refine hb.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hn
    rw [sub_div,div_self (by positivity),sub_sub_cancel]
  · intro hc
    have hl : 0 < 1-h := hd.compl.pos (by
      unfold Conjecture at hc
      push Not at hc
      obtain ⟨n,hn,hf⟩ := hc
      exact failure_positive_density hn (fun ⟨k,hk⟩ => hf k hk))
    let c := (h/2)*(1-h)
    have hc' : 0 < c := by unfold c; positivity
    obtain ⟨d,hd'⟩ := exists_nat_gt (1/(c/2))
    have hu := (div_lt_iff₀ (by positivity : 0 < c/2)).mp hd'
    have ht' := ht.div_const (c/2)
    rw [zero_div] at ht'
    exact ⟨d,squeeze_zero (fun _ => by positivity)
      (fun N => (le_div_iff₀ (by positivity)).mpr (fewPairs_le N d hu)) ht'⟩

/-- Positive upper density of qualifying sums for every denominator
would suffice, even with no uniform lower bound for that density. -/
theorem pair_integer_iff :
    (∀ d : ℕ, ∃ D : ℕ, ∀ L : ℕ, ∃ N ≥ L, N < D * fewPairs d N) ↔ Conjecture := by
  constructor
  · intro h
    by_contra hc
    obtain ⟨d,hd⟩ := fewPairs_dichotomy.2 hc
    obtain ⟨D,hD⟩ := h d
    have hu := hd.const_mul (D:ℝ)
    rw [mul_zero] at hu
    obtain ⟨L,hL⟩ := eventually_atTop.mp
      ((eventually_ge_atTop 1).and (hu.eventually (gt_mem_nhds zero_lt_one)))
    obtain ⟨N,hN,hn⟩ := hD L
    obtain ⟨hp,h⟩ := hL N hN
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul] at h
    exact not_lt_of_ge hn.le (by exact_mod_cast h)
  · intro hc d
    refine ⟨2,fun L => ?_⟩
    have h := fewPairs_dichotomy.1 hc d
    obtain ⟨N,⟨hL,hN⟩,hn⟩ := (((eventually_ge_atTop L).and (eventually_ge_atTop 1)).and
      (h.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1)))).exists
    rw [lt_div_iff₀ (by positivity)] at hn
    have hu : (N:ℝ) < 2 * fewPairs d N := by linarith
    exact ⟨N,hL,by exact_mod_cast hu⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
theorem pair_example : missedPairs 29 = 1 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
/-- The strict inequality includes sum 29 at d = 29 and excludes it at 30. -/
theorem pair_boundary : fewPairs 29 30 = 29 ∧ fewPairs 30 30 = 28 := by decide +kernel

end Collatz.Additive
