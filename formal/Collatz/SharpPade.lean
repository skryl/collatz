import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.Ring

/-!
# A finite Padé identity at eight and nine

Extract one coefficient of `(9-X)^N / (1-X)^(s+1)` over the integers.
The first expansion yields divisibility by a power of nine. The second
uses `9-X = (1-X)+8` and separates a multiple of a power of eight from
an error term whose sign is controlled by the parity of `r`.
-/

open Finset PowerSeries

namespace Collatz.Barrier.Strong.Pade

/-- The positive sum coming from terms of degree at most `s` in `1-X`. -/
def mainPart (N r s : ℕ) : ℕ :=
  ∑ i ∈ range (N + 1), if i ≤ s then
    N.choose i * (r+s-i).choose r * 8^(s-i) else 0

/-- The error term from the polynomial part, before applying its sign. -/
def remainder (N r s : ℕ) : ℕ :=
  ∑ i ∈ range (N + 1), if i ≤ s then 0 else
    N.choose i * (i-s-1).choose r * 8^(N-i)

private theorem expand (Z L : ℤ⟦X⟧) (b : ℤ) (N r : ℕ) :
    coeff r ((Z + C b)^N * L) =
      ∑ i ∈ range (N + 1), (N.choose i : ℤ) * b^(N-i) * coeff r (Z^i * L) := by
  rw [add_pow, Finset.sum_mul, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [show Z^i * C b ^ (N-i) * (N.choose i : ℤ⟦X⟧) * L =
       C ((N.choose i : ℤ) * b^(N-i)) * (Z^i * L) by
         rw [map_mul, map_pow, map_natCast]; ring, coeff_C_mul]

private theorem negX (L : ℤ⟦X⟧) (i r : ℕ) :
    coeff r ((-X)^i * L) = (-1 : ℤ)^i * (if i ≤ r then coeff (r-i) L else 0) := by
  rw [← coeff_X_pow_mul', ← coeff_C_mul, map_pow, map_neg, map_one, ← mul_assoc,
    ← mul_pow, neg_one_mul]

private theorem one_sub (N r : ℕ) :
    coeff r ((1 - X : ℤ⟦X⟧)^N) = (-1 : ℤ)^r * N.choose r := by
  have he := expand (-X) 1 1 N r
  rw [map_one, mul_one, add_comm, ← sub_eq_add_neg] at he
  rw [he]
  by_cases hr : r ≤ N
  · rw [sum_eq_single r]
    · rw [negX, ite_eq_left (le_refl r), Nat.sub_self]
      simp
      ring
    · intro i _ h
      rw [negX]
      split
      · next h' =>
          have hn : r-i ≠ 0 := by omega
          simp [hn]
      · ring
    · simp [hr]
  · rw [Nat.choose_eq_zero_of_lt (by omega : N < r), sum_eq_zero]
    · simp
    · intro i hi
      have hi' := mem_range.mp hi
      have hn : r-i ≠ 0 := by omega
      rw [negX, ite_eq_left (by omega)]
      simp [hn]

private theorem middle (i r s : ℕ) :
    coeff r ((1 - X)^i * (invOneSubPow ℤ (s+1)).val) =
      if i ≤ s then ((r+s-i).choose r : ℤ) else (-1 : ℤ)^r * (i-s-1).choose r := by
  split
  · next h =>
      rw [show s+1 = (s-i+1)+i by omega,
        one_sub_pow_mul_invOneSubPow_val_add_eq_invOneSubPow_val,
        invOneSubPow_val_succ_eq_mk_add_choose, coeff_mk,
        show r+s-i = s-i+r by omega, ← Nat.choose_symm (show r ≤ s-i+r by omega),
        Nat.add_sub_cancel]
  · next h =>
      conv_lhs => arg 2; lhs; rhs; rw [show i = (i-s-1)+(s+1) by omega]
      rw [one_sub_pow_add_mul_invOneSubPow_val_eq_one_sub_pow, one_sub]

/-- A signed congruence with two positive binomial sums. -/
theorem identity (N r s : ℕ) (hs : s ≤ N) :
    (9 : ℤ)^(N-r) ∣ 8^(N-s) * mainPart N r s + (-1 : ℤ)^r * remainder N r s := by
  let L := (invOneSubPow ℤ (s+1)).val
  have hdiv : (9 : ℤ)^(N-r) ∣ coeff r ((-X + C (9 : ℤ))^N * L) := by
    rw [expand]
    refine dvd_sum fun i _ => ?_
    by_cases h : i ≤ r
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
        (pow_dvd_pow 9 (Nat.sub_le_sub_left h N)) _) _
    · simp [negX, h]
  rw [show -X + C (9 : ℤ) = (1 - X) + C (8 : ℤ) by
        norm_num; ring, expand] at hdiv
  convert hdiv using 1
  unfold mainPart remainder L
  rw [Nat.cast_sum, Nat.cast_sum, Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  rw [middle]
  by_cases h : i ≤ s
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h, show N-i = N-s+(s-i) by omega,
      pow_add]
    push_cast
    ring
  · simp [h]
    ring

end Collatz.Barrier.Strong.Pade
