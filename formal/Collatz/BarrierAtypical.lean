import Collatz.BarrierAtypicalDef
import Collatz.BarrierTiltRate
import Collatz.BarrierAbsorb

/-!
# Counting atypical prefixes in one binary period

For each prefix that meets the global growth test but is not regular,
choose a segment witnessing the failure. Summing over all positions and
lengths costs only a quadratic factor.
-/

namespace Collatz.Barrier

open Finset

/-- Starts passing the global growth test and violating at least one local
growth test satisfy the strict exponential bound. -/
theorem atypical : ∃ K : ℝ, 0 < K ∧ ∀ k m : ℕ, 20000*m ≤ k → k < 20000*(m+1) →
    ∀ S : Finset ℕ, (∀ n ∈ S, 1 ≤ n ∧ n ≤ 2^k ∧
      2^k ≤ 3^oddInputs k n * 2^(3*m/5) ∧ ¬Regular k m n) →
      (S.card : ℝ) ≤ K * (2:ℝ)^k * (9658895/10000000:ℝ)^k := by
  obtain ⟨K, hK, hbound⟩ := absorb (9658893/10000000) (9658895/10000000)
    (by norm_num) (by norm_num) 2
  refine ⟨2*K, by positivity, ?_⟩
  intro k m _ hk S hs
  let I := range (k+1) ×ˢ range (k+1)
  let E := fun u : ℕ × ℕ => S.filter fun n =>
    u.1 + u.2 ≤ k ∧ u.2 ≤ 973*m ∧
    2^(u.2+26*m) < 3^oddInputs u.2 (shortcut^[u.1] n)
  have hsub : S ⊆ I.biUnion E := by
    intro n hn
    have h := (hs n hn).2.2.2
    unfold Regular at h
    push Not at h
    obtain ⟨i, v, hi, hv, hl⟩ := h
    refine mem_biUnion.mpr ⟨(i,v), mem_product.mpr ⟨mem_range.mpr ?_, mem_range.mpr ?_⟩,
      mem_filter.mpr ⟨hn, hi, hv, hl⟩⟩ <;> dsimp <;> omega
  have he (u : ℕ × ℕ) : ((E u).card : ℝ) ≤ 2 * (2 * (9658893/10000000:ℝ))^k := by
    rcases (E u).eq_empty_or_nonempty with h | ⟨x, hx⟩
    · rw [h, card_empty, Nat.cast_zero]
      positivity
    obtain ⟨_, hi, hv, _⟩ := mem_filter.mp hx
    apply segment_card k m u.1 u.2 hk hi hv
    · intro n hn
      obtain ⟨hn₁, hn₂, _⟩ := hs n (mem_filter.mp hn).1
      exact ⟨hn₁, hn₂⟩
    · exact fun n hn => (hs n (mem_filter.mp hn).1).2.2.1
    · exact fun _ hn => (mem_filter.mp hn).2.2.2
  calc
    _ ≤ ∑ u ∈ I, ((E u).card : ℝ) := by
      exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _u ∈ I, 2 * (2 * (9658893/10000000:ℝ))^k :=
      sum_le_sum fun u _ => he u
    _ = 2 * 2^k * (((k:ℝ)+1)^2 * (9658893/10000000:ℝ)^k) := by
      rw [sum_const, nsmul_eq_mul, mul_pow]
      simp only [I, card_product, card_range, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      ring
    _ ≤ 2 * 2^k * (K * (9658895/10000000:ℝ)^k) :=
      mul_le_mul_of_nonneg_left (hbound k) (by positivity)
    _ = _ := by ring

end Collatz.Barrier
