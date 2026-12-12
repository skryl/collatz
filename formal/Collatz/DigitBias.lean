import Collatz.Digit
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field

/-!
# Comparing bounded ternary digit tests

The supremum includes the original mass at each count. The scaled
form is useful after averaging an independent word.
-/

namespace Collatz.Digit

open Finset

theorem slice_le_mass (n p : ℕ) (f : ℕ → ℝ) (h : ∀ z, |f z| ≤ 1) :
    |slice n p f| ≤ mass n p := by
  unfold slice mass
  rw [abs_div, abs_of_pos (show 0 < (2:ℝ)^n by positivity), ← sum_filter]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (sum_le_sum (fun w _ => h (num n w)))
  simp

theorem bias_le {n p j : ℕ} {C : ℝ}
    (h : ∀ φ : Test (p+j), |slice n p φ.f| ≤ C) : bias n p j ≤ C :=
  ciSup_le h

theorem bias_le_mass (n p j : ℕ) : bias n p j ≤ mass n p :=
  bias_le fun φ => slice_le_mass n p _ φ.bound

theorem slice_le (n p j : ℕ) (φ : Test (p+j)) : |slice n p φ.f| ≤ bias n p j := by
  apply le_ciSup (f := fun ψ : Test (p+j) => |slice n p ψ.f|) _ φ
  exact ⟨mass n p, by
    rintro _ ⟨ψ, rfl⟩
    exact slice_le_mass n p _ ψ.bound⟩

theorem bias_nonneg (n p j : ℕ) : 0 ≤ bias n p j :=
  (abs_nonneg _).trans (slice_le n p j default)

theorem total_nonneg (n j : ℕ) : 0 ≤ total n j :=
  sum_nonneg fun p _ => bias_nonneg n p j

theorem slice_scaled (n p j : ℕ) (f : ℕ → ℝ) {C : ℝ} (hb : ∀ z, |f z| ≤ C)
    (hp : ∀ z, f (z + 3^(p+j+1)) = f z)
    (hc : ∀ z, f z + f (z+3^(p+j)) + f (z+2*3^(p+j)) = 0) :
    |slice n p f| ≤ bias n p j * C := by
  by_cases hz : C = 0
  · have hf : f = fun _ => 0 := funext fun z => abs_nonpos_iff.mp (hz ▸ hb z)
    simp [hf, hz, slice]
  have hC : 0 < C := lt_of_le_of_ne ((abs_nonneg _).trans (hb 0)) (Ne.symm hz)
  let φ : Test (p+j) := ⟨fun z => f z / C, fun z => by
      rw [abs_div, abs_of_pos hC]
      exact (div_le_one hC).mpr (hb z),
    fun z => by rw [hp],
    fun z => by rw [← add_div, ← add_div, hc, zero_div]⟩
  have he : slice n p φ.f = slice n p f / C := by
    unfold slice
    rw [← sum_filter, ← sum_filter]
    change (∑ w ∈ _, f (num n w) / C) / _ = _
    rw [← sum_div, div_right_comm]
  have hs := slice_le n p j φ
  rw [he, abs_div, abs_of_pos hC] at hs
  exact (div_le_iff₀ hC).mp hs

end Collatz.Digit
