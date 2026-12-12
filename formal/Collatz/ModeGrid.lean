import Collatz.ModeMass
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# The complete frequency grid

The mode grid is a finset indexed by actual unit complex numbers. It
includes every solution of the binary lift equation exactly once.
-/

namespace Collatz.Mode
open Finset Function ComplexConjugate
open scoped Classical
noncomputable section

def base (n : ℕ) (w : ℂ) := Complex.exp (Complex.log w / 2^n)
def root (n : ℕ) := Complex.exp (2 * Real.pi * Complex.I / ((2^n : ℕ) : ℂ))

theorem primitive (n : ℕ) : IsPrimitiveRoot (root n) (2^n) :=
  Complex.isPrimitiveRoot_exp (2^n) (by positivity)

theorem norm_eq {n : ℕ} {x w : ℂ} (hw : ‖w‖ = 1) (hx : x^(2^n) = w) : ‖x‖ = 1 := by
  rw [← hx, norm_pow] at hw
  by_contra hn
  rcases lt_or_gt_of_ne hn with h|h
  · exact (pow_lt_one₀ (norm_nonneg _) h (show (2:ℕ)^n ≠ 0 by positivity)).ne hw
  · exact (one_lt_pow₀ h (show (2:ℕ)^n ≠ 0 by positivity)).ne hw.symm

theorem base_pow {w : ℂ} (n : ℕ) (hw : ‖w‖ = 1) : base n w ^ (2^n) = w := by
  have hn : w ≠ 0 := by intro he; simp [he] at hw
  rw [base, ← Complex.exp_nat_mul, Nat.cast_pow, Nat.cast_ofNat,
    mul_div_cancel₀ _ (pow_ne_zero _ (by norm_num : (2:ℂ) ≠ 0)), Complex.exp_log hn]

def grid (n : ℕ) (w : ℂ) : Finset ℂ :=
  (range (2^n)).image (fun l => base n w * root n ^ l)

theorem mem_grid {n : ℕ} {w x : ℂ} (hw : ‖w‖ = 1) :
    x ∈ grid n w ↔ x^(2^n) = w := by
  have hb : base n w ≠ 0 := Complex.exp_ne_zero _
  constructor
  · intro h
    obtain ⟨l,_,rfl⟩ := mem_image.mp h
    rw [mul_pow, pow_right_comm (root n) l, base_pow _ hw,
      (primitive _).pow_eq_one, one_pow, mul_one]
  · intro hx
    have hn : w ≠ 0 := by intro he; simp [he] at hw
    have hh : (x/base n w)^(2^n) = 1 := by
      rw [div_pow, hx, base_pow _ hw, div_self hn]
    obtain ⟨l,hl,he⟩ := (primitive n).eq_pow_of_pow_eq_one hh
    exact mem_image.mpr ⟨l,mem_range.mpr hl,by rw [he,mul_div_cancel₀ _ hb]⟩

theorem grid_sum {M : Type*} [AddCommMonoid M] (n : ℕ) (w : ℂ) (f : ℂ → M) :
    (∑ x ∈ grid n w, f x) =
    ∑ l ∈ range (2^n), f (base n w * root n ^ l) := by
  apply sum_image
  intro a ha b hb he
  exact (primitive n).pow_inj (mem_range.mp ha) (mem_range.mp hb)
    (mul_left_cancel₀ (Complex.exp_ne_zero (Complex.log w / 2^n)) he)

theorem grid_parseval (n : ℕ) (f : ℕ → ℂ) {w : ℂ} (hw : ‖w‖ = 1) :
    (∑ x ∈ grid n w, ‖fourier n f x‖^2) =
      ((2:ℝ)^n)⁻¹ * ∑ a ∈ range (2^n), ‖f a‖^2 := by
  rw [grid_sum]
  exact fourier_mass n f (norm_eq hw (base_pow n hw)) (primitive n)

theorem prob (n : ℕ) {t : ℂ} (ht : ‖t‖ = 1) :
    (∑ p ∈ range (n+1), ∑ x ∈ grid n (t^(3^p)), ‖F n p t x‖^2) = 1 := by
  have h (p : ℕ) : (∑ x ∈ grid n (t^(3^p)), ‖F n p t x‖^2) = bin n p := by
    have hw : ‖t^(3^p)‖ = 1 := by rw [norm_pow, ht, one_pow]
    rw [grid_sum]
    exact mass n p ht (norm_eq hw (base_pow n hw)) (primitive n)
  simp_rw [h, bin]
  rw [← mul_sum, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat,
    inv_mul_cancel₀ (by positivity)]

theorem restricted_grid {i j p : ℕ} {t w : ℂ} (ht : ‖t‖ = 1)
    (hw : w ∈ grid j (t^(3^p))) {A : Finset ℕ} (ha : A ⊆ feasible i j p) :
    (∑ x ∈ grid i w, ‖part i j p t w x A‖^2) =
      ∑ q ∈ A, bin i q * ‖F j (p-q) t (lift j q (p-q) t w)‖^2 := by
  have hu : ‖t^(3^p)‖ = 1 := by rw [norm_pow, ht, one_pow]
  have hv := (mem_grid hu).mp hw
  have hn := norm_eq hu hv
  have hc := base_pow i hn
  have he : base i w ^ (2^(i+j)) = t^(3^p) := by rw [pow_add, pow_mul, hc, hv]
  have h := restricted ht (norm_eq hn hc) he (primitive i) ha
  rw [hc] at h
  rw [grid_sum]
  exact h

end
end Collatz.Mode
