import Collatz.ClockCos
import Collatz.Coverage
import Collatz.Passage

/-!
# Selecting periodic residues with controlled odd count

Periodicity identifies the count on positive anchors with the count on
the half-open residue interval. The first absolute moment bounds the
number outside the selected strip.
-/

namespace Collatz.Clock

open Finset
open scoped Classical

private theorem periodic_count {N : ℕ} {Q : ℕ → Prop} (hq : Function.Periodic Q N) :
    count Q N = ((range N).filter Q).card := by
  let f := fun w => if Q w then (1 : ℕ) else 0
  have h0 : f N = f 0 := by
    have he : Q N = Q 0 := by simpa using hq 0
    simp only [f, he]
  have hi : range (N + 1) = insert 0 (Icc 1 N) := by
    ext w
    simp only [mem_range, mem_insert, mem_Icc]
    omega
  have hs : (∑ w ∈ range (N + 1), f w) = f 0 + ∑ w ∈ Icc 1 N, f w := by
    rw [hi, sum_insert (by simp)]
  rw [sum_range_succ, h0, add_comm] at hs
  rw [count, anchors, card_filter, card_filter]
  exact (add_left_cancel hs).symm

/-- At most half the assumed frequency can lie outside the strip.
The length-zero prefix has centered count zero. -/
theorem selected {k p : ℕ} {Q : ℕ → Prop} (hp : 0 < p)
    (hq : Function.Periodic Q (2^k)) (hm : 2^k ≤ p * count Q (2^k)) :
    (2 : ℝ)^k / (2 * (p : ℝ)) ≤
      (((range (2^k)).filter (fun w => Q w ∧
        |(oddInputs k w : ℝ) - k / 2| ≤ p * Real.sqrt k)).card : ℝ) := by
  let T := (range (2^k)).filter Q
  let d := fun w => |(oddInputs k w : ℝ) - k / 2|
  let C := fun w => d w ≤ p * Real.sqrt k
  let B := T.filter fun w => ¬ C w
  have hb : (B.card : ℝ) * p ≤ (2 : ℝ)^k / 2 := by
    by_cases hk : k = 0
    · simp [B, C, d, hk, oddInputs]
    have hs : 0 < Real.sqrt k := Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hk)
    apply le_of_mul_le_mul_right _ hs
    calc
      _ = ∑ _w ∈ B, (p : ℝ) * Real.sqrt k := by rw [sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ ∑ w ∈ B, d w := by
        apply sum_le_sum
        intro w hw
        exact (lt_of_not_ge (mem_filter.mp hw).2).le
      _ ≤ ∑ w ∈ range (2^k), d w :=
        sum_le_sum_of_subset_of_nonneg
          ((filter_subset _ T).trans (filter_subset _ _)) (fun _ _ _ => abs_nonneg _)
      _ ≤ _ := by
        have hi := (div_le_iff₀ (by positivity)).mp (oddInputs_abs_mean_le_half k)
        change (∑ w ∈ range (2^k), d w) ≤ _ at hi
        linarith only [hi]
  have hc : ((T.filter C).card : ℝ) + B.card = T.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := T) C
  rw [periodic_count hq] at hm
  have hm' : (2 : ℝ)^k ≤ p * (T.card : ℝ) := by exact_mod_cast hm
  have ht : (2 : ℝ)^k / (2 * (p : ℝ)) ≤ (T.filter C).card := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [hb, hm', congrArg (fun x : ℝ => x * p) hc]
  rw [show T = (range (2^k)).filter Q from rfl, filter_filter] at ht
  exact ht

/-- Lower bound on a masked average from a pointwise bound on the strip. -/
theorem selected_avg {k p : ℕ} {Q : ℕ → Prop} (hp : 0 < p)
    (hq : Function.Periodic Q (2^k)) (hm : 2^k ≤ p * count Q (2^k))
    (f : ℕ → ℝ) (hf : ∀ w, 0 ≤ f w) {δ : ℝ} (hd : 0 < δ)
    (hw : ∀ w < 2^k, Q w → |(oddInputs k w : ℝ) - k / 2| ≤ p * Real.sqrt k → δ ≤ f w) :
    δ / (2 * (p : ℝ)) ≤ Passage.avg (2^k) (fun w => if Q w then f w else 0) := by
  let S := (range (2^k)).filter (fun w => Q w ∧
    |(oddInputs k w : ℝ) - k / 2| ≤ p * Real.sqrt k)
  rw [Passage.avg, Nat.cast_pow, Nat.cast_ofNat, le_div_iff₀ (by positivity)]
  calc
    _ = (2 : ℝ)^k / (2 * (p : ℝ)) * δ := by ring
    _ ≤ (S.card : ℝ) * δ := mul_le_mul_of_nonneg_right (selected hp hq hm) hd.le
    _ = ∑ _w ∈ S, δ := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ w ∈ S, if Q w then f w else 0 := by
      apply sum_le_sum
      intro w h
      obtain ⟨hl, hQ, hs⟩ := mem_filter.mp h
      rw [ite_eq_left hQ]
      exact hw w (mem_range.mp hl) hQ hs
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro w _ _
      exact ite_nonneg (hf w) le_rfl

end Collatz.Clock
