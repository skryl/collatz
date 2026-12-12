import Collatz.DigitTail
import Collatz.DigitBias
import Collatz.DigitTruncate
import Mathlib.Order.Interval.Finset.Nat

/-!
# A sum of ternary digit tests over all words

The count and numerator tails cost at most 1/L and 20/L per test.
For the remaining words, the count window is narrow enough to apply
the simultaneous estimate on truncated tests.
-/

namespace Collatz.Digit

open Finset

private theorem typical_power {n k L p : ℕ}
    (hk : 10*k ≤ n) (hL : 3 ≤ L) (hp : 2*p ≤ n + n/L^4) :
    3^(p+k) ≤ 2^n := by
  have hd : n / L^4 ≤ n / 81 :=
    Nat.div_le_div_left (Nat.pow_le_pow_left hL 4) (by decide)
  have he : (p+k)*8 ≤ 5*n := by omega
  apply (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 8 ≠ 0)).mp
  rw [← pow_mul, ← pow_mul]
  refine (Nat.pow_le_pow_right (by decide : 0 < 3) he).trans ?_
  rw [pow_mul, Nat.mul_comm n 8, pow_mul]
  exact Nat.pow_le_pow_left (by decide : 3^5 ≤ 2^8) n

private theorem typical_size {n L : ℕ} (hL : 3 ≤ L) (hn : L^10 ≤ n)
    (T : Finset ℕ) (hT : ∀ p ∈ T, ¬(n + n/L^4 < 2*p ∨ 2*p + n/L^4 < n)) :
    T.card * L^4 ≤ 2*n := by
  have ht : T ⊆ Icc ((n - n/L^4)/2) ((n + n/L^4)/2) := by
    intro p hp
    have := hT p hp
    rw [mem_Icc]
    omega
  have hc : T.card ≤ n/L^4 + 1 := by
    apply (card_le_card ht).trans
    rw [Nat.card_Icc]
    have : 0 ≤ n/L^4 := Nat.zero_le _
    omega
  have hl : L^4 ≤ n := (Nat.pow_le_pow_right (by omega : 0 < L) (by decide : 4 ≤ 10)).trans hn
  apply (Nat.mul_le_mul_right (L^4) hc).trans
  rw [Nat.add_mul, one_mul, two_mul]
  exact Nat.add_le_add (Nat.div_mul_le_self _ _) hl

private theorem slice_split (n p M : ℕ) (f : ℕ → ℝ) :
    slice n p f =
      slice n p (fun z => if z ≤ M then f z else 0) +
      slice n p (fun z => if z ≤ M then 0 else f z) := by
  unfold slice
  rw [← add_div, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro w _
  by_cases h : ones n w = p <;> by_cases u : num n w ≤ M <;> simp [h, u]

/-- Bound the sum of the first k digit tests beyond each word's count,
including the full probability of all discarded words. -/
theorem sum_slice_le (n k L : ℕ) (hk : 10*k ≤ n) (hL : 3 ≤ L) (hn : L^10 ≤ n)
    (φ : ∀ p j : ℕ, Test (p+j)) :
    (∑ p ∈ range (n+1), ∑ j ∈ range k, slice n p (φ p j).f) ≤
    25 * (n : ℝ) / L := by
  let bad := fun p => n + n/L^4 < 2*p ∨ 2*p + n/L^4 < n
  let S := (range (n+1)).filter bad
  let T := (range (n+1)).filter fun p => ¬bad p
  have hkn : k ≤ n := by omega
  have hbad : (∑ p ∈ S, ∑ j ∈ range k, slice n p (φ p j).f) ≤ (k : ℝ) / L := by
    calc
      _ ≤ ∑ p ∈ S, ∑ _j ∈ range k, mass n p :=
        sum_le_sum fun p _ => sum_le_sum fun j _ =>
          (le_abs_self _).trans (slice_le_mass n p _ (φ p j).bound)
      _ = (k : ℝ) * ∑ p ∈ S, mass n p := by
        simp only [sum_const, card_range, nsmul_eq_mul, mul_sum]
      _ ≤ (k : ℝ) * (1 / L) := mul_le_mul_of_nonneg_left (mass_tail n L hL hn) (Nat.cast_nonneg k)
      _ = _ := by rw [← mul_div_assoc, mul_one]
  have hT : ∀ p ∈ T, p ≤ n ∧ 3^(p+k) ≤ 2^n := by
    intro p hp
    obtain ⟨h₁, h₂⟩ := mem_filter.mp hp
    exact ⟨Nat.le_of_lt_succ (mem_range.mp h₁), typical_power hk hL (not_lt.mp (fun h => h₂ (.inl h)))⟩
  have hc := typical_size hL hn T (fun _ hp => (mem_filter.mp hp).2)
  have hgood : (∑ p ∈ T, ∑ j ∈ range k, slice n p (φ p j).f) ≤
      4 * (n : ℝ) / L + 20 * (k : ℝ) / L := by
    refine le_trans ?_ (add_le_add (sum_truncated_le n k L T hT hc hkn hL φ)
      (sum_removed_le n k L T (by omega) φ))
    rw [← sum_add_distrib]
    refine sum_le_sum fun p _ => ?_
    rw [← sum_add_distrib]
    exact sum_le_sum fun j _ => (slice_split n p (L^2 * 2^n) (φ p j).f).le
  rw [← sum_filter_add_sum_filter_not _ bad]
  refine (add_le_add hbad hgood).trans ?_
  rw [← add_div, ← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg L)
  linarith only [Nat.cast_le (α := ℝ) |>.mpr hkn]

end Collatz.Digit
