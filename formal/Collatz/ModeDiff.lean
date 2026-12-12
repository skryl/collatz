import Collatz.ModeGrid
import Collatz.PairLifting
import Collatz.PairTail

/-!
# Restricted difference estimate for the twisted transform

The bin weights used on high lifts count both endpoints of each
unmerged adjacent edge, including the last edge of a period.
-/

namespace Collatz.Mode
open Finset Function ComplexConjugate
open scoped Classical
noncomputable section

def high (x : ℂ) : Prop := 1 / (2 : ℝ) ≤ ‖1-x‖

def diff (f : ℕ → ℂ) (a : ℕ) := f (a+1)-f a

theorem diff_id (i : ℕ) (f : ℕ → ℂ) {x : ℂ} (h : f (2^i) * x^(2^i) = f 0) :
    x * fourier i (diff f) x = (1-x) * fourier i f x := by
  have hs : (∑ a ∈ range (2^i), f (a+1)*x^(a+1)) = ∑ a ∈ range (2^i), f a * x^a := by
    have hh := sum_range_succ' (fun a => f a * x^a) (2^i)
    rw [sum_range_succ, h, pow_zero, mul_one] at hh
    exact (add_right_cancel hh).symm
  have hd : x * (∑ a ∈ range (2^i), diff f a * x^a) =
      (1-x) * (∑ a ∈ range (2^i), f a * x^a) := by
    calc
      _ = ∑ a ∈ range (2^i), (f (a+1)*x^(a+1) - x*(f a*x^a)) := by
        rw [mul_sum]
        refine sum_congr rfl fun a _ => ?_
        rw [diff, pow_succ]
        ring
      _ = _ := by rw [sum_sub_distrib, hs, ← mul_sum]; ring
  unfold fourier
  rw [mul_left_comm, hd, mul_left_comm]

theorem high_bound (i : ℕ) (f : ℕ → ℂ) {w : ℂ}
    (hw : ‖w‖ = 1) (h : f (2^i) * w = f 0) :
    (∑ x ∈ grid i w with high x, ‖fourier i f x‖^2) ≤
       4 * (((2:ℝ)^i)⁻¹ * ∑ a ∈ range (2^i), ‖diff f a‖^2) := by
  rw [← grid_parseval i _ hw, mul_sum, sum_filter]
  refine sum_le_sum fun x hx => ?_
  have he := (mem_grid hw).mp hx
  have hn := norm_eq hw he
  have hp := congrArg norm (diff_id i f (x := x) (he.symm ▸ h))
  rw [norm_mul, hn, one_mul, norm_mul] at hp
  split
  · next h₁ =>
    unfold high at h₁
    have h₂ : (1:ℝ)/4 ≤ ‖1-x‖^2 := by nlinarith
    rw [hp, mul_pow]
    nlinarith [mul_le_mul_of_nonneg_right h₂ (sq_nonneg ‖fourier i f x‖)]
  · positivity

theorem row_period {i : ℕ} {w : ℂ} {A : Finset ℕ} {v : ℕ → ℂ}
    (hv : ∀ q ∈ A, (v q)^(3^q) = w) (hn : ∀ q ∈ A, ‖v q‖ = 1)
    (C : ℕ → ℂ) :
    row i A v C (2^i) * w = row i A v C 0 := by
  have ho : oddInputs i (2^i) = oddInputs i 0 := by simpa using oddInputs_lift i 0 1
  have hs : shortcut^[i] (2^i) = shortcut^[i] 0 + 3^oddInputs i 0 := by
    simpa using shortcut_lift i 0 1
  simp only [row, ho, hs]
  split
  · next h =>
    have hc : conj (v (oddInputs i 0)) * v (oddInputs i 0) = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn _ h]
      simp
    rw [← hv _ h, pow_add]
    calc
      _ = ((conj (v (oddInputs i 0))) ^ (shortcut^[i] 0) * C (oddInputs i 0)) *
          ((conj (v (oddInputs i 0)) * v (oddInputs i 0)) ^ (3 ^ oddInputs i 0)) := by
        rw [mul_pow]; ring
      _ = _ := by rw [hc, one_pow, mul_one]
  · rw [zero_mul]

def loss (i q : ℕ) : ℝ :=
  ((2:ℝ)^i)⁻¹ * ∑ a ∈ range (2^i),
    Pair.unmerged i 0 0 a (a+1) *
      ((if oddInputs i a = q then 1 else 0) + (if oddInputs i (a+1) = q then 1 else 0))

theorem loss_nonneg (i q : ℕ) : 0 ≤ loss i q := by
  unfold loss Pair.unmerged
  positivity

theorem loss_sum (i : ℕ) :
    ∑ q ∈ range (i+1), loss i q = 2 * fair Pair.step i Pair.alive (0,1) := by
  have h := Pair.shifts_eq_fair i 0 1
  simp only [zero_add, Nat.add_comm 1, Nat.cast_one, Nat.cast_zero, sub_zero] at h
  simp only [loss, ← mul_sum]
  rw [sum_comm, ← h]
  have he (a : ℕ) : (∑ q ∈ range (i+1), if oddInputs i a = q then (1:ℝ) else 0) = 1 := by
    simp [odd_le i a]
  simp only [← mul_sum, sum_add_distrib, he, one_add_one_eq_two, ← sum_mul]
  ring

theorem loss_limit : ∃ C : ℝ, 0 < C ∧ ∀ i : ℕ, 0 < i →
    Real.sqrt i * (∑ q ∈ range (i+1), loss i q) ≤ C := by
  obtain ⟨K,hK,h⟩ := Pair.tailBound
  have hp : 0 ≤ Pair.moment (0,1) := by unfold Pair.moment; positivity
  refine ⟨2*(K * (1 + ((0:ℕ):ℝ) + Pair.moment (0,1))), by positivity, ?_⟩
  intro i hi
  rw [loss_sum, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h i hi (0,1)) (by norm_num)

private theorem row_norm {i : ℕ} {A : Finset ℕ} {v : ℕ → ℂ}
    (hn : ∀ q ∈ A, ‖v q‖ = 1) (C : ℕ → ℂ) (a : ℕ) :
    ‖row i A v C a‖^2 =
      ∑ q ∈ A, (if oddInputs i a = q then (1:ℝ) else 0) * ‖C q‖^2 := by
  by_cases h : oddInputs i a ∈ A
  · rw [sum_eq_single_of_mem _ h]
    · simp [row, h, norm_pow, hn _ h]
    · intro q _ hne
      rw [ite_eq_right (Ne.symm hne), zero_mul]
  · rw [sum_eq_zero]
    · simp [row, h]
    · intro q hq
      have hh : oddInputs i a ≠ q := by rintro rfl; exact h hq
      rw [ite_eq_right hh, zero_mul]

private theorem diff_norm {i : ℕ} {A : Finset ℕ} {v : ℕ → ℂ}
    (hn : ∀ q ∈ A, ‖v q‖ = 1) (C : ℕ → ℂ) (a : ℕ) :
    ‖diff (row i A v C) a‖^2 ≤
      2 * ∑ q ∈ A, Pair.unmerged i 0 0 a (a+1) *
        ((if oddInputs i a = q then 1 else 0) + (if oddInputs i (a+1) = q then 1 else 0)) *
          ‖C q‖^2 := by
  simp only [mul_assoc, ← mul_sum, add_mul, sum_add_distrib, ← row_norm hn C]
  simp only [Pair.unmerged, zero_add]
  split
  · next h =>
    obtain ⟨ho,hs⟩ := h
    simp [diff,row,ho,hs]
  · rw [one_mul, diff]
    have haa (x y : ℂ) : ‖x-y‖^2 ≤ 2*(‖y‖^2+‖x‖^2) := by
      nlinarith [norm_sub_le x y, norm_nonneg (x-y), norm_nonneg x,
        norm_nonneg y, sq_nonneg (‖x‖-‖y‖)]
    exact haa _ _

theorem row_high {i : ℕ} {w : ℂ} {A : Finset ℕ} {v : ℕ → ℂ}
    (hw : ‖w‖ = 1) (hv : ∀ q ∈ A, (v q)^(3^q) = w) (hn : ∀ q ∈ A, ‖v q‖ = 1)
    (C : ℕ → ℂ) :
    (∑ x ∈ grid i w with high x, ‖∑ q ∈ A, F i q (v q) x * C q‖^2) ≤
      8 * ∑ q ∈ A, loss i q * ‖C q‖^2 := by
  simp_rw [← fourier_row]
  refine (high_bound i _ hw (row_period hv hn C)).trans ?_
  have h := sum_le_sum (s := range (2^i)) (fun a _ => diff_norm (i := i) hn C a)
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h (show 0 ≤ ((2:ℝ)^i)⁻¹ by positivity))
    (show (0:ℝ) ≤ 4 by norm_num)).trans ?_
  rw [← mul_sum, sum_comm]
  simp only [loss, mul_assoc, sum_mul, mul_sum]
  apply le_of_eq
  apply sum_congr rfl
  intro q _
  apply sum_congr rfl
  intro a _
  ring

/-- Equation (5), using the slightly larger high-frequency set
defined by chord length at least a half. -/
theorem restricted_high {i j p : ℕ} {t w : ℂ} (ht : ‖t‖ = 1)
    (hw : w ∈ grid j (t^(3^p))) {A : Finset ℕ} (ha : A ⊆ feasible i j p) :
    (∑ x ∈ grid i w with high x, ‖part i j p t w x A‖^2) ≤
      8 * ∑ q ∈ A, loss i q * ‖F j (p-q) t (lift j q (p-q) t w)‖^2 := by
  have hu : ‖t^(3^p)‖ = 1 := by rw [norm_pow, ht, one_pow]
  have he := (mem_grid hu).mp hw
  have hn := norm_eq hu he
  have hq (q : ℕ) (hq : q ∈ A) : w^(2^j) = t^(3^(q+(p-q))) := by
    have hh := mem_range.mp (mem_filter.mp (ha hq)).1
    rw [Nat.add_sub_of_le (show q ≤ p by omega), he]
  exact row_high hn (fun q h => (lift_spec hn ht (hq q h)).1)
    (fun q h => norm_lift hn ht (hq q h)) (fun q => F j (p-q) t (lift j q (p-q) t w))

end
end Collatz.Mode
