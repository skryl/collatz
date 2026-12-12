import Collatz.ZPadeKernel
import Mathlib.Tactic.Ring

/-!
# Interlacing bounds for the Chebyshev factorial quotient
-/

namespace Collatz.Barrier.Strong.Pade

open Nat

private def base : ℕ := 1007769600000
private def up (n : ℕ) :=
  (30*n+1)*(30*n+7)*(30*n+11)*(30*n+13)*(30*n+17)*(30*n+19)*(30*n+23)*(30*n+29)
private def down (n : ℕ) :=
  (30*n+6)*(30*n+10)*(30*n+12)*(30*n+15)*(30*n+18)*(30*n+20)*(30*n+24)*(30*n+30)

set_option maxHeartbeats 800000 in
private theorem product (n : ℕ) :
    (30*n+1).ascFactorial 30 * (n+1) * down n =
      base * ((15*n+1).ascFactorial 15 * (10*n+1).ascFactorial 10 *
        (6*n+1).ascFactorial 6) * up n := by
  unfold base up down
  simp only [Nat.ascFactorial_succ, Nat.ascFactorial_zero]
  ring

private theorem weight_step (n : ℕ) :
    weight (n+1) * down n = base * weight n * up n := by
  have ht : top (n+1) = top n * ((30*n+1).ascFactorial 30 * (n+1)) := by
    rw [top, top, Nat.mul_succ, ← Nat.factorial_mul_ascFactorial, Nat.factorial_succ]
    ring
  have hb : bot (n+1) = bot n * ((15*n+1).ascFactorial 15 *
      (10*n+1).ascFactorial 10 * (6*n+1).ascFactorial 6) := by
    simp only [bot, Nat.mul_succ, ← Nat.factorial_mul_ascFactorial]
    ring
  apply Nat.eq_of_mul_eq_mul_right (bot_pos (n+1))
  rw [mul_right_comm (weight (n+1)), weight_identity, ht, mul_assoc, product, hb,
    ← weight_identity n]
  ring

private theorem up_le (n : ℕ) : up n ≤ down n := by
  unfold up down
  repeat' first | apply Nat.mul_le_mul | omega

private theorem down_le (n : ℕ) :
    down n * (30*n+1) ≤ up n * (30*(n+1)+1) := by
  let U := (30*n+7)*(30*n+11)*(30*n+13)*(30*n+17)*(30*n+19)*(30*n+23)*(30*n+29)
  rw [show up n * (30*(n+1)+1) = (U * (30*(n+1)+1)) * (30*n+1) by unfold up U; ring]
  apply Nat.mul_le_mul_right
  unfold down U
  repeat' first | apply Nat.mul_le_mul | omega

theorem weight_upper (n : ℕ) : weight n ≤ 2^(40*n) := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Nat.mul_succ, pow_add, mul_comm]
    apply Nat.le_of_mul_le_mul_right _ (show 0 < down n by unfold down; positivity)
    rw [weight_step]
    exact Nat.mul_le_mul (Nat.mul_le_mul (show base ≤ 2^40 by decide) ih) (up_le n)

private theorem weight_lower_aux (n : ℕ) :
    base^n ≤ weight n * (30*n+1) := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [pow_succ']
    apply Nat.le_of_mul_le_mul_right _ (show 0 < down n by unfold down; positivity)
    calc
      _ ≤ base * (weight n * (30*n+1)) * down n :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ih)
      _ = base * weight n * (down n * (30*n+1)) := by ring
      _ ≤ base * weight n * (up n * (30*(n+1)+1)) := Nat.mul_le_mul_left _ (down_le n)
      _ = _ := by rw [← mul_assoc, ← weight_step]; ring

private theorem linear_upper {n : ℕ} (hn : 320 ≤ n) : (30*n+1)^20 ≤ 2^n := by
  have aux (q : ℕ) (hq : 16 ≤ q) : 600*(q+1) ≤ 2^q := by
    induction q,hq using Nat.le_induction with
    | base => decide
    | succ q _ ih => rw [pow_succ]; omega
  have h := aux (n/20) (by omega)
  calc
    _ ≤ (2^(n/20))^20 := Nat.pow_le_pow_left (by omega) _
    _ ≤ _ := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)

set_option exponentiation.threshold 1024 in
theorem weight_lower {n : ℕ} (hn : 320 ≤ n) : 2^(796*n) ≤ (weight n)^20 := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos n)
  calc
    _ = (2^797)^n := by rw [← pow_mul, ← pow_add, show 796*n+n = 797*n by omega]
    _ ≤ (base^20)^n := Nat.pow_le_pow_left (by decide) _
    _ = (base^n)^20 := by rw [pow_right_comm]
    _ ≤ (weight n * (30*n+1))^20 := Nat.pow_le_pow_left (weight_lower_aux n) _
    _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_left _ (linear_upper hn)

end Collatz.Barrier.Strong.Pade
