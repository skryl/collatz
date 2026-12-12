import Collatz.Digit

/-!
# Concatenating and decoding reversed words

The low bits are the first block. Appending a final bit doubles the
numerator and adds an odd multiple of that bit, so parity recovers it.
-/

namespace Collatz.Digit

open Finset

theorem ones_append (m n x y : ℕ) (hx : x < 2 ^ m) :
    ones (m+n) (x + 2^m*y) = ones m x + ones n y := by
  induction m generalizing x with
  | zero =>
    have : x = 0 := by simpa using hx
    simp [this, ones]
  | succ m ih =>
    rw [Nat.succ_add, ones, ones, pow_succ', mul_assoc, Nat.add_mul_mod_self_left,
      Nat.add_mul_div_left _ _ (by decide), ih]
    · exact (add_assoc _ _ _).symm
    · rwa [Nat.div_lt_iff_lt_mul (by decide), ← pow_succ]

theorem num_append (m n x y : ℕ) (hx : x < 2 ^ m) :
    num (m+n) (x + 2^m*y) = 2^n * num m x + 3^(ones m x)*num n y := by
  induction m generalizing x with
  | zero =>
    have : x = 0 := by simpa using hx
    simp [this, ones, num]
  | succ m ih =>
    rw [Nat.succ_add, num, num, ones, pow_succ' 2 m, mul_assoc,
      Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (by decide), ih]
    · rw [pow_add, pow_add]
      ring
    · rwa [Nat.div_lt_iff_lt_mul (by decide), ← pow_succ]

private theorem split_last {n w : ℕ} (hw : w < 2^(n+1)) :
    ones (n+1) w = ones n (w % 2^n) + w / 2^n ∧
    num (n+1) w = 2 * num n (w % 2^n) + 3^(ones n (w % 2^n)) * (w / 2^n) ∧
    w / 2^n < 2 := by
  have hp : 0 < (2 : ℕ) ^ n := by positivity
  have hb : w / 2^n < 2 := by rwa [Nat.div_lt_iff_lt_mul hp, ← pow_succ']
  have h₁ := ones_append n 1 (w % 2^n) (w / 2^n) (Nat.mod_lt _ hp)
  have h₂ := num_append n 1 (w % 2^n) (w / 2^n) (Nat.mod_lt _ hp)
  rw [Nat.mod_add_div] at h₁ h₂
  refine ⟨h₁.trans ?_, h₂.trans ?_, hb⟩ <;> simp [ones, num, Nat.mod_eq_of_lt hb]

private theorem last_bit (x p b : ℕ) (hb : b < 2) : (2*x + 3^p*b) % 2 = b := by
  have ht : (3 : ℕ)^p % 2 = 1 := by
    rw [Nat.pow_mod, show 3 % 2 = 1 by decide, one_pow]
    decide
  rw [Nat.mul_add_mod, Nat.mul_mod, ht, one_mul, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hb]

/-- At fixed length and count the integer numerator determines every bit. -/
theorem num_inj {n x y : ℕ} (hx : x < 2^n) (hy : y < 2^n)
    (hp : ones n x = ones n y) (he : num n x = num n y) : x = y := by
  induction n generalizing x y with
  | zero =>
    simp only [pow_zero] at hx hy
    omega
  | succ n ih =>
    obtain ⟨hpx, hex, hbx⟩ := split_last hx
    obtain ⟨hpy, hey, hby⟩ := split_last hy
    rw [hpx, hpy] at hp
    rw [hex, hey] at he
    have hb := congrArg (· % 2) he
    rw [last_bit _ _ _ hbx, last_bit _ _ _ hby] at hb
    rw [hb] at hp he
    have hc := Nat.add_right_cancel hp
    rw [hc] at he
    have hm := ih (Nat.mod_lt x (by positivity)) (Nat.mod_lt y (by positivity)) hc
      (Nat.mul_left_cancel (by decide) (Nat.add_right_cancel he))
    calc
      x = x % 2^n + 2^n * (x / 2^n) := (Nat.mod_add_div _ _).symm
      _ = y := by rw [hm, hb, Nat.mod_add_div]

private theorem sum_blocks {α : Type} [AddCommMonoid α] (a b : ℕ) (f : ℕ → α) :
    (∑ w ∈ range (a*b), f w) = ∑ y ∈ range b, ∑ x ∈ range a, f (x+a*y) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ, sum_range_add, sum_range_succ, ih]
    simp_rw [Nat.add_comm (a*b)]

/-- Split the uniform binary word sum into independent block sums. -/
theorem sum_append {α : Type} [AddCommMonoid α] (m n : ℕ) (f : ℕ → α) :
    (∑ w ∈ range (2^(m+n)), f w) =
      ∑ x ∈ range (2^m), ∑ y ∈ range (2^n), f (x+2^m*y) := by
  rw [pow_add, sum_blocks, sum_comm]

end Collatz.Digit
