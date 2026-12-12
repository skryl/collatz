import Collatz.BarrierBlocks

/-!
# The sum of the five rounded contributions
-/

namespace Collatz.Barrier

open Finset Function
open scoped Classical

/-- The high P bits of the contribution of steps b through b+u. -/
noncomputable def mark (k P b u n : ℕ) : ℕ :=
  high P (k+P-b) (oddInputs (b+u) n) u (piece b u n)

/-- Keep a strict upper rounding inequality, including at the end of the word. -/
theorem mark_spec (k P b u n : ℕ) (hb : b ≤ k) :
    contribution k P b u n < 2^(k+P) ∧
    2^k * mark k P b u n ≤ contribution k P b u n ∧
    contribution k P b u n < 2^k * mark k P b u n + 2^k := by
  let z := src (k+P-b) (oddInputs (b+u) n) (offset u (piece b u n))
  have hz : z < 2^(k+P-b) := src_lt _ _ _
  have ht := Nat.mul_lt_mul_of_pos_left hz (Nat.two_pow_pos b)
  rw [← pow_add, Nat.add_sub_of_le (by omega : b ≤ k+P)] at ht
  refine ⟨ht, ?_⟩
  change 2^k * (z / 2^(k+P-b-P)) ≤ 2^b*z ∧
    2^b*z < 2^k * (z / 2^(k+P-b-P)) + 2^k
  have he : (2:ℕ)^k = 2^b * 2^(k-b) := by rw [← pow_add, Nat.add_sub_of_le hb]
  have h₁ := Nat.mul_div_le z (2^(k-b))
  have h₂ := Nat.mod_lt z (Nat.two_pow_pos (k-b))
  have h₃ := Nat.mod_add_div z (2^(k-b))
  rw [show k+P-b-P = k-b by omega, he, mul_assoc, ← mul_add]
  exact ⟨Nat.mul_le_mul_left _ h₁, Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos _)⟩

/-- The long blocks begin at 0 and b. The unrounded sum recovers the start. -/
noncomputable def total (k P b u n : ℕ) : ℕ :=
  contribution k P 0 u n + contribution k P u (b-u) n + contribution k P b u n +
  contribution k P (b+u) (k-(b+u)) n + contribution k P k P n

noncomputable def rounded (k P b u n : ℕ) : ℕ :=
  mark k P 0 u n + mark k P u (b-u) n + mark k P b u n +
  mark k P (b+u) (k-(b+u)) n + mark k P k P n

theorem total_mod (k P b u n : ℕ) (hu : u ≤ b) (hb : b+u ≤ k) :
    total k P b u n ≡ n [MOD 2^(k+P)] := by
  have h₁ := (tracks_zero k P n).step u (by omega)
  rw [zero_add, zero_add] at h₁
  have h₂ := h₁.step (b-u) (by omega)
  rw [Nat.add_sub_of_le hu] at h₂
  have h₃ := (h₂.step u (by omega)).step (k-(b+u)) hb
  rw [Nat.add_sub_of_le hb] at h₃
  exact (h₃.step P le_rfl).finish

theorem rounded_spec (k P b u n : ℕ) (hb : b+u ≤ k) :
    total k P b u n < 5 * 2^(k+P) ∧
    2^k * rounded k P b u n ≤ total k P b u n ∧
    total k P b u n < 2^k * rounded k P b u n + 5 * 2^k := by
  have h₀ := mark_spec k P 0 u n (by omega)
  have h₁ := mark_spec k P u (b-u) n (by omega)
  have h₂ := mark_spec k P b u n (by omega)
  have h₃ := mark_spec k P (b+u) (k-(b+u)) n hb
  have h₄ := mark_spec k P k P n le_rfl
  unfold total rounded
  simp only [mul_add]
  omega

/-- On one initial period, the sum of the high bits has at most thirty
possible values. The endpoint n = 2^k is included. -/
theorem rounded_pair (k P b u n : ℕ) (hu : u ≤ b) (hb : b+u ≤ k)
    (hp : 0 < P) (hn : n ≤ 2^k) :
    ∃ q < 5, ∃ d < 6, rounded k P b u n + d = 2^P * q + 1 := by
  let S := total k P b u n
  let q := S / 2^(k+P)
  let R := rounded k P b u n
  have hm : n < 2^(k+P) :=
    hn.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  have ht : S % 2^(k+P) = n := Eq.trans (total_mod k P b u n hu hb)
    (Nat.mod_eq_of_lt hm)
  have hs : n + 2^k * (2^P * q) = S := by
    rw [← mul_assoc, ← pow_add]
    simpa only [ht] using Nat.mod_add_div S (2^(k+P))
  obtain ⟨h₁,h₂,h₃⟩ := rounded_spec k P b u n hb
  have hq : q < 5 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr h₁
  have hi : R ≤ 2^P * q + 1 := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos k)
    rw [mul_add, mul_one]
    have h : S ≤ 2^k * (2^P * q) + 2^k := by rw [← hs]; omega
    exact h₂.trans h
  have hj : 2^P * q < R + 5 := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2^k)
    rw [mul_add, mul_comm (2^k) 5]
    exact lt_of_le_of_lt (by rw [← hs]; omega : 2^k * (2^P * q) ≤ S) h₃
  change ∃ q < 5, ∃ d < 6, R + d = 2^P * q + 1
  exact ⟨q, hq, 2^P*q + 1 - R, by omega, by omega⟩

end Collatz.Barrier
