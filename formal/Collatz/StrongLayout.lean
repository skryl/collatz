import Collatz.BarrierShape

/-!
# The high digits of a translated interval
-/

namespace Collatz.Barrier.Strong

open Finset Function
open scoped Classical

/-- A complete period can straddle the boundary between two successive upper quotients. -/
def heads (k P lo : ℕ) : Finset ℕ :=
  {lo / 2^k % 2^P, (lo / 2^k + 1) % 2^P}

theorem heads_card (k P lo : ℕ) : (heads k P lo).card ≤ 2 := by
  exact (card_insert_le _ _).trans (by simp)

theorem mem_heads {n k P lo : ℕ} (h : lo ≤ n) (h' : n < lo + 2^k) :
    n / 2^k % 2^P ∈ heads k P lo := by
  have hl : lo / 2^k ≤ n / 2^k := Nat.div_le_div_right h
  have hr : n / 2^k ≤ (lo + 2^k) / 2^k := Nat.div_le_div_right h'.le
  rw [Nat.add_div_right _ (Nat.two_pow_pos _)] at hr
  unfold heads
  rcases (show n / 2^k = lo / 2^k ∨ n / 2^k = lo / 2^k + 1 by omega) with e | e <;>
    simp [e]

theorem rounded_at (k P b u n : ℕ) (hu : u ≤ b) (hb : b+u ≤ k) :
    ∃ q < 5, ∃ d < 6,
      rounded k P b u n + d = 2^P * q + n / 2^k % 2^P := by
  let S := total k P b u n
  let q := S / 2^(k+P)
  let R := rounded k P b u n
  obtain ⟨h₁,h₂,h₃⟩ := rounded_spec k P b u n hb
  have hq : q < 5 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr h₁
  have hm : S % 2^(k+P) = n % 2^(k+P) := total_mod k P b u n hu hb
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

theorem interval_inj {k P lo i j : ℕ}
    (hi : lo ≤ i ∧ i < lo + 2^k) (hj : lo ≤ j ∧ j < lo + 2^k)
    (hm : i ≡ j [MOD 2^(k+P)]) : i = j := by
  have hp : 2^k ≤ (2:ℕ)^(k+P) := Nat.pow_le_pow_right (by decide) (by omega)
  apply hm.eq_of_abs_lt
  rw [abs_lt]
  constructor <;> omega

end Collatz.Barrier.Strong
