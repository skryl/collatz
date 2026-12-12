import Collatz.StrongLayout

/-!
# Two independent lengths in the five-block sum
-/

namespace Collatz.Barrier.Strong.Y

open Finset Function
open scoped Classical

/-- The long blocks begin at 0 and b. The unrounded sum recovers the start. -/
noncomputable def total (k P b L J n : ℕ) : ℕ :=
  contribution k P 0 L n + contribution k P L (b-L) n + contribution k P b J n +
  contribution k P (b+J) (k-(b+J)) n + contribution k P k P n

noncomputable def rounded (k P b L J n : ℕ) : ℕ :=
  mark k P 0 L n + mark k P L (b-L) n + mark k P b J n +
  mark k P (b+J) (k-(b+J)) n + mark k P k P n

theorem total_mod (k P b L J n : ℕ) (hL : L ≤ b) (hJ : b+J ≤ k) :
    total k P b L J n ≡ n [MOD 2^(k+P)] := by
  have h₁ := (tracks_zero k P n).step L (by omega)
  rw [zero_add, zero_add] at h₁
  have h₂ := h₁.step (b-L) (by omega)
  rw [Nat.add_sub_of_le hL] at h₂
  have h₃ := (h₂.step J (by omega)).step (k-(b+J)) hJ
  rw [Nat.add_sub_of_le hJ] at h₃
  exact (h₃.step P le_rfl).finish

theorem rounded_spec (k P b L J n : ℕ) (hL : L ≤ b) (hJ : b+J ≤ k) :
    total k P b L J n < 5 * 2^(k+P) ∧
    2^k * rounded k P b L J n ≤ total k P b L J n ∧
    total k P b L J n < 2^k * rounded k P b L J n + 5 * 2^k := by
  have h₀ := mark_spec k P 0 L n (by omega)
  have h₁ := mark_spec k P L (b-L) n (by omega)
  have h₂ := mark_spec k P b J n (by omega)
  have h₃ := mark_spec k P (b+J) (k-(b+J)) n hJ
  have h₄ := mark_spec k P k P n le_rfl
  unfold total rounded
  simp only [mul_add]
  omega

theorem rounded_at (k P b L J n : ℕ) (hL : L ≤ b) (hJ : b+J ≤ k) :
    ∃ q < 5, ∃ d < 6,
      rounded k P b L J n + d = 2^P * q + n / 2^k % 2^P := by
  let S := total k P b L J n
  let q := S / 2^(k+P)
  let R := rounded k P b L J n
  obtain ⟨h₁,h₂,h₃⟩ := rounded_spec k P b L J n hL hJ
  have hq : q < 5 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr h₁
  have hm : S % 2^(k+P) = n % 2^(k+P) := total_mod k P b L J n hL hJ
  have hh : S / 2^k % 2^P = n / 2^k % 2^P := by
    rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self n, ← pow_add, hm]
  have hs : 2^P * q + n / 2^k % 2^P = S / 2^k := by
    rw [← hh, show q = S / 2^k / 2^P by rw [Nat.div_div_eq_div_mul, ← pow_add]]
    exact Nat.div_add_mod _ _
  have hi : R ≤ S / 2^k := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr
    ((mul_comm R _).le.trans h₂)
  have hj : S / 2^k < R+5 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), add_mul, mul_comm R]
    exact h₃
  exact ⟨q,hq,S / 2^k - R,by omega,by rw [hs]; exact Nat.add_sub_of_le hi⟩

end Collatz.Barrier.Strong.Y
