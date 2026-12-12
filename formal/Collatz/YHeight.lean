import Collatz.YSlide
import Collatz.BarrierSplit

/-!
# Both endpoint height bounds at a single split
-/

namespace Collatz.Barrier.Strong.Y

open Finset Function

/-- The lower slope on each prefix yields a second bound for the initial numerator. -/
theorem TallAt.numerator {k m W G n : ℕ} (h : TallAt k m W G n) (u : ℕ) (hu : u ≤ k+1000*m) :
    offset u n ≤ u * 3^oddInputs u n * 2^(W+G) := by
  induction u with
  | zero => simp [offset, oddInputs]
  | succ u ih =>
    rw [offset_append, piece, odd_mod, offset_mod, oddInputs_add_steps, pow_add]
    have he : offset 1 (shortcut^[u] n) ≤ 1 := by
      rw [first_offset 0]
      simp [oddInputs, offset]
      omega
    have hb := (h u (by omega)).trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) (show oddInputs u n ≤ oddInputs u n +
        oddInputs 1 (shortcut^[u] n) by omega)))
    rw [pow_add] at hb
    apply (Nat.add_le_add (Nat.mul_le_mul_left _ (ih (by omega))) (Nat.mul_le_mul hb he)).trans
    exact le_of_eq (by ring)

theorem Tall.numerator {k m G n : ℕ} (h : Tall k m G n) (u : ℕ) (hu : u ≤ k+1000*m) :
    offset u n ≤ u * 3^oddInputs u n * 2^(11*m/5+G) :=
  TallAt.numerator h u hu

/-- A split with product at least both the binary span and the ternary
span. If the original cut misses the latter, use the left endpoint. -/
theorem split_both (J x : ℕ) :
    ∃ u v : ℕ, u+v ≤ J ∧ v ≤ oddInputs J x ∧
      oddInputs (J-u) (piece u (J-u) x) = v ∧ offset J x ≤ J*2^u*3^v ∧
      2^J ≤ 2^u * 3^v ∧ 3^oddInputs J x ≤ 2^u*3^v := by
  obtain ⟨u,hu,v,_,hc,ho,hp⟩ := split_height J x
  by_cases hh : 3^oddInputs J x ≤ 2^u*3^v
  · have hv := count_le (J-u) (piece u (J-u) x)
    have he := piece_count u (J-u) x
    rw [hc, Nat.add_sub_of_le hu] at he
    exact ⟨u,v,by omega,by omega,hc,ho,hp,hh⟩
  · have he := le_of_not_ge hh
    refine ⟨0,oddInputs J x,by simpa using count_le J x,le_rfl,?_,?_,?_,?_⟩
    · simp [piece, odd_mod]
    · rw [pow_zero, mul_one]
      rw [mul_assoc] at ho
      exact ho.trans (Nat.mul_le_mul_left _ he)
    · simpa using hp.trans he
    · simp

end Collatz.Barrier.Strong.Y
