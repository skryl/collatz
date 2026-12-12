import Collatz.ModeSplit

/-!
# Disjoint prefix counts and Parseval over all binary lifts
-/

namespace Collatz.Mode
open Finset Function ComplexConjugate
noncomputable section

/-- Prefix counts have the exact binomial law over a period. -/
theorem choose_sum (n q : ℕ) :
    (∑ a ∈ range (2^n), if oddInputs n a = q then (1:ℝ) else 0) = n.choose q := by
  induction n generalizing q with
  | zero => cases q <;> simp [oddInputs, Nat.choose]
  | succ n ih =>
    rw [pow_succ', range_product, sum_range_succ, sum_range_one]
    have h0 (a : ℕ) : oddInputs (n+1) (0+2*a) = oddInputs n a := by
      rw [zero_add, oddInputs, shortcut_even, Nat.mul_mod_right, Nat.add_zero]
    have h1 (a : ℕ) : oddInputs (n+1) (1+2*a) = oddInputs n (3*a+2) + 1 := by
      rw [Nat.add_comm 1 (2*a), oddInputs, shortcut_odd]
      omega
    cases q with
    | zero =>
      simp only [h0, h1, Nat.succ_ne_zero, ↓reduceIte, sum_const_zero, add_zero, ih,
        Nat.choose_zero_right]
    | succ q =>
      simp only [h0, h1, Nat.add_right_cancel_iff]
      have ha := range_affine n 1 2 (fun a => if oddInputs n a = q then (1:ℝ) else 0)
        (fun a => by rw [show oddInputs n (a+2^n) = oddInputs n a by
          simpa using oddInputs_lift n a 1])
      simp only [pow_one, Nat.add_comm 2 (3*_)] at ha
      rw [ha, ih, ih, Nat.choose_succ_succ, Nat.cast_add, add_comm]

def row (n : ℕ) (A : Finset ℕ) (v C : ℕ → ℂ) (a : ℕ) : ℂ :=
  let q := oddInputs n a
  if q ∈ A then (conj (v q))^(shortcut^[n] a) * C q else 0

def bin (n q : ℕ) : ℝ := ((2:ℝ)^n)⁻¹ * n.choose q

theorem row_sq (n : ℕ) (A : Finset ℕ) (v C : ℕ → ℂ)
    (hv : ∀ q ∈ A, ‖v q‖ = 1) :
    (∑ a ∈ range (2^n), ‖row n A v C a‖^2) =
    ∑ q ∈ A, (n.choose q : ℝ) * ‖C q‖^2 := by
  simp_rw [← choose_sum, sum_mul]
  rw [sum_comm (s := A)]
  refine sum_congr rfl fun a _ => ?_
  unfold row
  by_cases h : oddInputs n a ∈ A
  · rw [sum_eq_single_of_mem _ h]
    · simp [h, norm_pow, hv _ h]
    · intro q _ hne
      rw [ite_eq_right (Ne.symm hne), zero_mul]
  · rw [sum_eq_zero]
    · simp [h]
    · intro q hq
      have hn : oddInputs n a ≠ q := by rintro rfl; exact h hq
      rw [ite_eq_right hn, zero_mul]

def fourier (n : ℕ) (g : ℕ → ℂ) (x : ℂ) : ℂ :=
  ((2:ℂ)^n)⁻¹ * ∑ a ∈ range (2^n), g a * x^a

theorem fourier_row (n : ℕ) (A : Finset ℕ) (v C : ℕ → ℂ) (x : ℂ) :
    fourier n (row n A v C) x = ∑ q ∈ A, F n q (v q) x * C q := by
  simp only [fourier, F, mul_assoc, mul_sum, sum_mul]
  rw [sum_comm (s := A)]
  refine sum_congr rfl fun a _ => ?_
  by_cases h : oddInputs n a ∈ A
  · rw [sum_eq_single_of_mem _ h]
    · simp only [row, h, ↓reduceIte, atom]
      ring
    · intro q _ hn
      simp [atom, Ne.symm hn]
  · rw [sum_eq_zero]
    · simp [row, h]
    · intro q hq
      have hn : oddInputs n a ≠ q := by rintro rfl; exact h hq
      simp [atom, hn]

theorem fourier_mass (n : ℕ) (g : ℕ → ℂ) {x ζ : ℂ} (hx : ‖x‖ = 1)
    (hz : IsPrimitiveRoot ζ (2^n)) :
    (∑ l ∈ range (2^n), ‖fourier n g (x*ζ^l)‖^2) =
      ((2:ℝ)^n)⁻¹ * ∑ a ∈ range (2^n), ‖g a‖^2 := by
  have hp := Additive.parseval (2^n) (fun a => g a * x^a) hz le_rfl
  simp only [fourier, norm_mul, norm_inv, norm_pow, Complex.norm_ofNat, mul_pow, ← mul_assoc,
    ← mul_sum]
  simp only [norm_mul, norm_pow, hx, one_pow, mul_one, Nat.cast_pow, Nat.cast_ofNat] at hp
  rw [hp]
  field_simp

theorem row_mass (i : ℕ) (A : Finset ℕ) (v C : ℕ → ℂ)
    (hv : ∀ q ∈ A, ‖v q‖ = 1) {x ζ : ℂ}
    (hx : ‖x‖ = 1) (hz : IsPrimitiveRoot ζ (2^i)) :
    (∑ l ∈ range (2^i), ‖∑ q ∈ A, F i q (v q) (x*ζ^l) * C q‖^2) =
      ∑ q ∈ A, bin i q * ‖C q‖^2 := by
  simp_rw [← fourier_row]
  rw [fourier_mass i _ hx hz, row_sq i A v C hv, mul_sum]
  simp only [bin, mul_assoc]

/-- Equation (4), with an arbitrary subset of feasible counts. -/
theorem restricted {i j p : ℕ} {t x ζ : ℂ} (ht : ‖t‖ = 1) (hx : ‖x‖ = 1)
    (he : x^(2^(i+j)) = t^(3^p)) (hz : IsPrimitiveRoot ζ (2^i))
    {A : Finset ℕ} (ha : A ⊆ feasible i j p) :
    (∑ l ∈ range (2^i), ‖part i j p t (x^(2^i)) (x*ζ^l) A‖^2) =
      ∑ q ∈ A, bin i q * ‖F j (p-q) t (lift j q (p-q) t (x^(2^i)))‖^2 := by
  apply row_mass i A (fun q => lift j q (p-q) t (x^(2^i)))
    (fun q => F j (p-q) t (lift j q (p-q) t (x^(2^i)))) _ hx hz
  intro q hq
  have hh := mem_range.mp (mem_filter.mp (ha hq)).1
  exact (cut_id ht hx he (show q ≤ p by omega)).2.2

theorem mass (n p : ℕ) {t x ζ : ℂ} (ht : ‖t‖ = 1) (hx : ‖x‖ = 1)
    (hz : IsPrimitiveRoot ζ (2^n)) :
    (∑ l ∈ range (2^n), ‖F n p t (x*ζ^l)‖^2) = bin n p := by
  simpa using row_mass n {p} (fun _ => t) (fun _ => 1) (fun _ _ => ht) hx hz

end
end Collatz.Mode
