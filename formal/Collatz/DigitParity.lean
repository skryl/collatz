import Collatz.Digit
import Collatz.Parity

/-!
# From shortcut trajectories to reversed binary words

The last parity becomes the low bit of the index. The numerator of
this word is the additive term in the integer affine identity. This
identity also recovers the source modulo the full binary period.
-/

namespace Collatz.Digit

open Finset

private def reversed : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t+1, n => shortcut^[t] n % 2 + 2 * reversed t n

private theorem reversed_lt (t n : ℕ) : reversed t n < 2^t := by
  induction t with
  | zero => simp [reversed]
  | succ t ih =>
    rw [reversed, pow_succ]
    omega

private theorem last_count (t n : ℕ) :
    oddInputs (t+1) n = oddInputs t n + shortcut^[t] n % 2 := by
  rw [oddInputs_add_steps]
  simp [oddInputs]

private theorem reversed_count (t n : ℕ) : ones t (reversed t n) = oddInputs t n := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [last_count, ones, reversed, Nat.add_mul_mod_self_left, Nat.mod_mod,
      Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (Nat.mod_lt _ (by decide : 0 < 2)),
      zero_add, ih, add_comm]

private theorem double_shortcut (n : ℕ) : 2 * shortcut n = 3^(n % 2) * n + n % 2 := by
  unfold shortcut
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h] <;> omega

private theorem affine (t n : ℕ) :
    2^t * shortcut^[t] n = 3^(oddInputs t n) * n + num t (reversed t n) := by
  induction t with
  | zero => simp [oddInputs, num]
  | succ t ih =>
    rw [pow_succ, Function.iterate_succ_apply', mul_assoc, double_shortcut,
      last_count, pow_add, num, reversed, Nat.add_mul_mod_self_left, Nat.mod_mod,
      Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (Nat.mod_lt _ (by decide : 0 < 2)),
      zero_add]
    calc
      _ = 3^(shortcut^[t] n % 2) * (2^t * shortcut^[t] n) + (shortcut^[t] n % 2) * 2^t := by
        ring
      _ = _ := by rw [ih]; ring

theorem homogeneous_le (t n : ℕ) : 3^(oddInputs t n) * n ≤ 2^t * shortcut^[t] n := by
  rw [affine]
  exact Nat.le_add_right _ _

private theorem cancel_odd {t p x y : ℕ} (h : 3^p * x ≡ 3^p * y [MOD 2^t]) :
    x ≡ y [MOD 2^t] := by
  have hc : (2^t).Coprime (3^p) := Nat.Coprime.pow_right p (Nat.Coprime.pow_left t (by decide))
  exact Nat.ModEq.cancel_left_of_coprime hc h

private theorem reversed_mod {t x y : ℕ} (h : reversed t x = reversed t y) :
    x ≡ y [MOD 2^t] := by
  have hzero (z : ℕ) : 3^(oddInputs t z) * z + num t (reversed t z) ≡ 0 [MOD 2^t] := by
    rw [← affine, Nat.modEq_zero_iff_dvd]
    exact dvd_mul_right _ _
  have hx := hzero x
  rw [← reversed_count, h, reversed_count] at hx
  exact cancel_odd (Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) (hx.trans (hzero y).symm))

/-- Over one full binary period on an odd progression, the count and
additive term have exactly the distribution of the reversed word data. -/
theorem reindex (t g b : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ u ∈ range (2^t), f (oddInputs t (b+3^g*u))
      (2^t * shortcut^[t] (b+3^g*u) - 3^(oddInputs t (b+3^g*u)) * (b+3^g*u))) =
      ∑ w ∈ range (2^t), f (ones t w) (num t w) := by
  let index (u : ℕ) := reversed t (b+3^g*u)
  have hinj : Set.InjOn index ↑(range (2^t)) := by
    intro x hx y hy he
    have h := reversed_mod (t := t) (x := b+3^g*x) (y := b+3^g*y) he
    have hm := cancel_odd (Nat.ModEq.add_left_cancel (Nat.ModEq.refl b) h)
    exact hm.eq_of_lt_of_lt (mem_range.mp hx) (mem_range.mp hy)
  have hfull : (range (2^t)).image index = range (2^t) := by
    apply eq_of_subset_of_card_le _ (card_image_iff.mpr hinj).ge
    intro w hw
    obtain ⟨u, _, rfl⟩ := mem_image.mp hw
    exact mem_range.mpr (reversed_lt _ _)
  have hsum := sum_image (f := fun w => f (ones t w) (num t w)) hinj
  rw [hfull] at hsum
  rw [hsum]
  apply sum_congr rfl
  intro u _
  dsimp [index]
  rw [reversed_count, affine, Nat.add_sub_cancel_left]

end Collatz.Digit
