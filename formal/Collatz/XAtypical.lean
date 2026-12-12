import Collatz.XTall
import Collatz.XTiltRate
import Collatz.BarrierAbsorb

/-!
# Counting atypical prefixes on a translated binary period

Taking the union over the two positions and lengths costs at most
a polynomial of degree four. The estimate permits empty segments.
-/

namespace Collatz.Barrier.Strong.X

open Finset

/-- Atypical starts passing the final growth test satisfy the strict rate
uniformly in the location of the initial period. -/
theorem atypical : ∃ K : ℝ, 0 < K ∧ ∀ k m G : ℕ, 14000*m ≤ k → k < 14000*(m+1) → G ≤ 70*m →
    ∀ (lo : ℕ) (S : Finset ℕ), (∀ n ∈ S, lo ≤ n ∧ n < lo+2^k ∧
      2^k ≤ 3^oddInputs k n * 2^(11*m/5+G) ∧ ¬Regular k m n) →
      (S.card : ℝ) ≤ K * (2:ℝ)^k * 2^G * (9655/10000:ℝ)^k := by
  obtain ⟨K, hK, hbound⟩ := absorb (965499/1000000) (9655/10000)
    (by norm_num) (by norm_num) 4
  refine ⟨2048*K, by positivity, ?_⟩
  intro k m G _ hk _ lo S hs
  let I := range (k+1) ×ˢ range (k+1) ×ˢ range (k+1) ×ˢ range (k+1)
  let E := fun w : ℕ × ℕ × ℕ × ℕ => S.filter fun n =>
    w.1+w.2.1 ≤ w.2.2.1 ∧ w.2.2.1+w.2.2.2 ≤ k ∧
    w.2.1 ≤ 1000*m ∧ w.2.2.2 ≤ 1000*m ∧
    2^(w.2.1+w.2.2.2+116*m) < 3^(oddInputs w.2.1 (shortcut^[w.1] n) +
      oddInputs w.2.2.2 (shortcut^[w.2.2.1] n))
  have hsub : S ⊆ I.biUnion E := by
    intro n hn
    have h := (hs n hn).2.2.2
    unfold Regular at h
    push Not at h
    obtain ⟨i, u, j, v, hi, hj, hu, hv, hl⟩ := h
    refine mem_biUnion.mpr ⟨(i,u,j,v), ?_, mem_filter.mpr ⟨hn, hi, hj, hu, hv, hl⟩⟩
    simp only [I, mem_product, mem_range]
    omega
  have he (w : ℕ × ℕ × ℕ × ℕ) :
      ((E w).card : ℝ) ≤ 2^G * (2048 * (2 * (965499/1000000:ℝ))^k) := by
    rcases (E w).eq_empty_or_nonempty with h | ⟨x,hx⟩
    · rw [h, card_empty, Nat.cast_zero]
      positivity
    obtain ⟨_, hi, hj, hu, hv, _⟩ := mem_filter.mp hx
    apply segment_card k m G _ _ _ _ hk hi hj (by omega) lo
    · intro n hn
      obtain ⟨hn₁, hn₂, _⟩ := hs n (mem_filter.mp hn).1
      exact ⟨hn₁, hn₂⟩
    · exact fun n hn => (hs n (mem_filter.mp hn).1).2.2.1
    · exact fun _ hn => (mem_filter.mp hn).2.2.2.2.2
  calc
    _ ≤ ∑ w ∈ I, ((E w).card : ℝ) := by
      exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _w ∈ I, 2^G * (2048 * (2 * (965499/1000000:ℝ))^k) :=
      sum_le_sum fun w _ => he w
    _ = 2048 * 2^k * 2^G * (((k:ℝ)+1)^4 * (965499/1000000:ℝ)^k) := by
      rw [sum_const, nsmul_eq_mul, mul_pow]
      simp only [I, card_product, card_range, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      ring
    _ ≤ 2048 * 2^k * 2^G * (K * (9655/10000:ℝ)^k) :=
      mul_le_mul_of_nonneg_left (hbound k) (by positivity)
    _ = _ := by ring

end Collatz.Barrier.Strong.X
