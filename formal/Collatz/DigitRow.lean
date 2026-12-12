import Collatz.Digit
import Mathlib.Data.Nat.ModEq

/-!
# Averages on ternary progressions after a binary prefix

For the odd modulus `3^h`, the integer `(3^h + 1) / 2` inverts
multiplication by two. This gives an explicit least residue for the
endpoint.
-/

namespace Collatz.Digit

open Finset

/-- The least nonnegative solution of `2^t * r ≡ z [MOD 3^h]`. -/
def rowResidue (t h z : ℕ) : ℕ :=
  (((3^h + 1) / 2)^t * z) % 3^h

theorem rowResidue_lt (t h z : ℕ) : rowResidue t h z < 3^h :=
  Nat.mod_lt _ (by positivity)

theorem rowResidue_modEq (t h z : ℕ) :
    2^t * rowResidue t h z ≡ z [MOD 3^h] := by
  have hodd : 3^h % 2 = 1 := by rw [Nat.pow_mod]; simp
  have hi : 2 * ((3^h + 1) / 2) ≡ 1 [MOD 3^h] := by
    rw [show 2 * ((3^h + 1) / 2) = 3^h + 1 by omega, Nat.add_comm]
    exact Nat.add_mod_right _ _
  unfold rowResidue
  refine ((Nat.mod_modEq _ _).mul_left (2^t)).trans ?_
  rw [← Nat.mul_assoc, ← mul_pow]
  simpa only [one_pow, one_mul] using (hi.pow t).mul_right z

theorem rowResidue_eq_mod (t h z y : ℕ) (hy : 2^t*y ≡ z [MOD 3^h]) :
    rowResidue t h z = y % 3^h := by
  have hc : Nat.Coprime (3^h) (2^t) :=
    ((show Nat.Coprime 3 2 by decide).pow_left h).pow_right t
  have he := Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one
    ((rowResidue_modEq t h z).trans hy.symm)
  simpa only [Nat.ModEq, Nat.mod_eq_of_lt (rowResidue_lt t h z)] using he

/-- Average of the length-`M` progression starting at the least residue.
For an empty progression the average is zero. -/
noncomputable def row (t g M : ℕ) (f : ℕ → ℝ) (p z : ℕ) : ℝ :=
  (∑ i ∈ range M, f (rowResidue t (p+g) z + 3^(p+g)*i)) / M

theorem row_period (t g M : ℕ) (f : ℕ → ℝ) (p z : ℕ) :
    row t g M f p (z+3^(p+g)) = row t g M f p z := by
  have hz : z + 3^(p+g) ≡ z [MOD 3^(p+g)] := Nat.add_mod_right _ _
  have hr : rowResidue t (p+g) (z+3^(p+g)) = rowResidue t (p+g) z :=
    hz.mul_left _
  rw [row, row, hr]

theorem row_bound (t g M : ℕ) (f : ℕ → ℝ) (hf : ∀ n, f n ∈ Set.Icc (0:ℝ) 1)
    (p z : ℕ) : row t g M f p z ∈ Set.Icc (0:ℝ) 1 := by
  unfold row
  constructor
  · exact div_nonneg (sum_nonneg fun _ _ => (hf _).1) (Nat.cast_nonneg M)
  · apply div_le_one_of_le₀ _ (Nat.cast_nonneg M)
    calc
      _ ≤ ∑ _i ∈ range M, (1 : ℝ) := sum_le_sum fun _ _ => (hf _).2
      _ = M := by simp

end Collatz.Digit
