import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-!
# A finite convolution deficit

Two independent translates give an exact sum of squares. When their
first digits differ, a short sequence of shifts connects any two points
over one first digit. This controls oscillation inside the digit cells.
-/

namespace Collatz.Carry

open Finset
noncomputable section

variable {G B : Type*} [Fintype G]

private theorem weighted_square (s f : G → ℝ) (hs : ∑ x, s x = 1) :
    ∑ x, ∑ y, s x * s y * (f x - f y)^2 =
      2 * (∑ x, s x * f x ^ 2) - 2 * (∑ x, s x * f x)^2 := by
  have he (x y : G) : s x * s y * (f x - f y)^2 =
      s x * f x ^ 2 * s y + s x * (s y * f y ^ 2) -
        (2 * (s x * f x)) * (s y * f y) := by ring
  simp only [he, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul, hs]
  ring

variable [AddCommGroup G]

def sqMass (p : G → ℝ) := ∑ x, p x ^ 2

def conv (p s : G → ℝ) (z : G) := ∑ x, s x * p (z-x)

def shiftLoss (p : G → ℝ) (x y : G) := ∑ z, (p (z-x) - p (z-y))^2

theorem shiftLoss_nonneg (p : G → ℝ) (x y : G) : 0 ≤ shiftLoss p x y :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem gain_identity (p s : G → ℝ) (hs : ∑ x, s x = 1) :
    ∑ x, ∑ y, s x * s y * shiftLoss p x y =
       2 * (sqMass p - sqMass (conv p s)) := by
  have hshift (x : G) : ∑ z, p (z-x)^2 = sqMass p :=
    (Equiv.subRight x).sum_comp (fun z => p z ^ 2)
  have htotal : ∑ z, ∑ x, s x * p (z-x)^2 = sqMass p := by
    rw [sum_comm]
    simp only [← mul_sum, hshift, ← sum_mul, hs, one_mul]
  calc
    _ = ∑ z, ∑ x, ∑ y, s x * s y * (p (z-x) - p (z-y))^2 := by
      unfold shiftLoss
      simp only [mul_sum]
      rw [sum_comm (f := fun z x => ∑ y, s x * s y * (p (z-x) - p (z-y))^2)]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = ∑ z, (2 * (∑ x, s x * p (z-x)^2) - 2 * (conv p s z)^2) :=
      sum_congr rfl fun z _ => weighted_square s (fun x => p (z-x)) hs
    _ = _ := by rw [sum_sub_distrib, ← mul_sum, ← mul_sum, htotal, ← mul_sub]; rfl

private theorem walk (p : G → ℝ) (x y z : G) (n : ℕ) :
    |p (z + n • (x-y)) - p z| ≤ (n : ℝ) * Real.sqrt (shiftLoss p x y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, ← add_assoc, Nat.cast_succ, add_mul, one_mul, add_comm
      ((n:ℝ) * Real.sqrt (shiftLoss p x y))]
    refine (abs_sub_le _ (p (z+n • (x-y))) _).trans (add_le_add ?_ ih)
    set w := z + n • (x-y)
    rw [abs_sub_comm]
    apply Real.abs_le_sqrt
    have h := single_le_sum (s := univ) (a := w+x)
      (f := fun u => (p (u-x) - p (u-y))^2) (fun _ _ => sq_nonneg _) (mem_univ _)
    rw [add_sub_cancel_right, add_sub_assoc] at h
    exact h

/-- A walk of at most the group order connects any two points in a
digit cell whenever the two given translation labels have different digits. -/
def Connects (digit : G → B) : Prop :=
  ∀ x y : G, digit x ≠ digit y → ∀ u v : G, digit u = digit v →
    ∃ n : ℕ, n ≤ Fintype.card G ∧ u = v + n • (x-y)

variable [DecidableEq B]

def uncertainty (digit : G → B) (s : G → ℝ) :=
  ∑ x, ∑ y, if digit x = digit y then 0 else s x * s y

omit [AddCommGroup G] in
theorem uncertainty_bound (digit : G → B) (s : G → ℝ)
    (h : ∀ x, 0 ≤ s x) (hs : ∑ x, s x = 1) :
    uncertainty digit s ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · exact sum_nonneg fun x _ => sum_nonneg fun y _ =>
      by split <;> [exact le_rfl; exact mul_nonneg (h x) (h y)]
  calc
    uncertainty digit s ≤ ∑ x, ∑ y, s x * s y := by
      apply sum_le_sum
      intro x _
      apply sum_le_sum
      intro y _
      split
      · exact mul_nonneg (h x) (h y)
      · exact le_rfl
    _ = 1 := by simp only [← mul_sum, hs, mul_one]

omit [DecidableEq B] in
theorem osc_le (p : G → ℝ) {digit : G → B} (hc : Connects digit)
    {x y : G} (hxy : digit x ≠ digit y)
    (rep : G → G) (hr : ∀ z, digit z = digit (rep z)) :
    (∑ z, |p z - p (rep z)|)^2 ≤
      (Fintype.card G:ℝ)^4 * shiftLoss p x y := by
  let Q := (Fintype.card G:ℝ)
  have h (z : G) : |p z - p (rep z)| ≤ Q * Real.sqrt (shiftLoss p x y) := by
    obtain ⟨n,hn,hz⟩ := hc x y hxy z (rep z) (hr z)
    calc
      _ = |p (rep z + n • (x-y)) - p (rep z)| := congrArg (fun a => |p a - p (rep z)|) hz
      _ ≤ (n:ℝ) * Real.sqrt (shiftLoss p x y) := walk p x y _ n
      _ ≤ _ := mul_le_mul_of_nonneg_right (by unfold Q; exact_mod_cast hn) (Real.sqrt_nonneg _)
  have hh := sum_le_sum (s := univ) (fun z _ => h z)
  rw [sum_const, card_univ, nsmul_eq_mul] at hh
  refine (pow_le_pow_left₀ (sum_nonneg fun z _ => abs_nonneg _) hh 2).trans_eq ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (shiftLoss_nonneg _ _ _)]
  unfold Q
  ring

/-- Weighted deficit for any nonnegative score dominated by the total
deviation from a representative value on each digit cell. -/
theorem osc_gain (p s : G → ℝ) {digit : G → B} (hc : Connects digit)
    (h : ∀ x, 0 ≤ s x) (hs : ∑ x, s x = 1)
    (rep : G → G) (hr : ∀ z, digit z = digit (rep z)) {b : ℝ}
    (hb : 0 ≤ b) (ho : b ≤ ∑ z, |p z - p (rep z)|) :
    uncertainty digit s * b^2 ≤
       2 * (Fintype.card G:ℝ)^4 * (sqMass p - sqMass (conv p s)) := by
  have hp := pow_le_pow_left₀ hb ho 2
  calc
    _ ≤ (Fintype.card G:ℝ)^4 * ∑ x, ∑ y, s x * s y * shiftLoss p x y := by
      unfold uncertainty
      simp only [sum_mul, mul_sum]
      refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
      split
      · rw [zero_mul]
        exact mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (h x) (h y))
          (shiftLoss_nonneg _ _ _))
      · rename_i hxy
        have hosc := hp.trans (osc_le p hc hxy rep hr)
        exact (mul_le_mul_of_nonneg_left hosc (mul_nonneg (h x) (h y))).trans_eq (by ring)
    _ = _ := by rw [gain_identity _ _ hs]; ring

theorem gain_nonneg (p s : G → ℝ) (h : ∀ x, 0 ≤ s x) (hs : ∑ x, s x = 1) :
    0 ≤ sqMass p - sqMass (conv p s) := by
  have h0 : 0 ≤ ∑ x, ∑ y, s x * s y * shiftLoss p x y :=
    sum_nonneg fun x _ => sum_nonneg fun y _ =>
      mul_nonneg (mul_nonneg (h x) (h y)) (shiftLoss_nonneg _ _ _)
  rw [gain_identity p s hs] at h0
  linarith

theorem small_osc (p s : G → ℝ) {digit : G → B} (hc : Connects digit)
    (h : ∀ x, 0 ≤ s x) (hs : ∑ x, s x = 1)
    (rep : G → G) (hr : ∀ z, digit z = digit (rep z)) {b : ℝ}
    (hb : 0 ≤ b) (ho : b ≤ ∑ z, |p z - p (rep z)|) (η : ℝ) (hη : 0 < η) :
    uncertainty digit s * b ≤ η +
      2 * (Fintype.card G:ℝ)^4 / η * (sqMass p - sqMass (conv p s)) := by
  obtain ⟨hu,hu'⟩ := uncertainty_bound digit s h hs
  rcases le_total b η with h₁ | h₁
  · refine ((mul_le_of_le_one_left hb hu').trans h₁).trans (le_add_of_nonneg_right ?_)
    exact mul_nonneg (by positivity) (gain_nonneg _ _ h hs)
  · refine le_add_of_nonneg_of_le hη.le ?_
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hη).mpr
    rw [mul_assoc]
    refine le_trans ?_ (osc_gain p s hc h hs rep hr hb ho)
    rw [sq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁ hb) hu

end
end Collatz.Carry
