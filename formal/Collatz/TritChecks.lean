import Collatz.TritBlocks

/-!
# Decoding the checked trit inequalities
-/

namespace Collatz.Trit

private theorem check_mod {c : ℕ} (hc : c%3 ≠ 0) :
    checkRow (c%729) = true := by
  have h := checked (i := c%729/9) (by omega)
  unfold chunk at h
  have e := pick_checked h (i := c%9/3) (by omega)
  rw [Bool.and_eq_true] at e
  rcases show c%729 = 9*(c%729/9)+3*(c%9/3)+1 ∨
      c%729 = 9*(c%729/9)+3*(c%9/3)+2 by omega with h₁ | h₂
  · rw [h₁]
    exact e.1
  · rw [h₂]
    exact e.2

theorem A_bound (c x : ℕ) : 1 ≤ A c x ∧ A c x ≤ 10^10 := by
  unfold A
  dsimp only
  omega

theorem A_congr {c x c' x' : ℕ} (hc : c%243 = c'%243) (hx : x%243 = x'%243) :
    A c x = A c' x' := by
  unfold A
  rw [hc, hx]

theorem U_bound (c x : ℕ) : 1 ≤ U c x ∧ U c x ≤ 10^10 := by
  unfold U
  omega

theorem U_congr {c x c' x' : ℕ} (hc : c%729 = c'%729) (hx : x%729 = x'%729) :
    U c x = U c' x' := by
  unfold U raw
  rw [hc, hx]

theorem W_bound (c x : ℕ) : 1 ≤ W c x ∧ W c x ≤ 10^9 := by
  unfold W
  dsimp only
  omega

theorem W_congr {c x c' x' : ℕ} (hc : c%729 = c'%729) (hx : x%729 = x'%729) :
    W c x = W c' x' := by
  unfold W
  rw [hc, hx]

private theorem steps {c : ℕ} (hc : c%3 ≠ 0) (x : ℕ) :
    checkU (c%729) (x%729) = true ∧ Nat.ble 1 (raw (c%729) (x%729)) = true := by
  have h := check_mod hc
  rw [checkRow, Bool.and_eq_true] at h
  have z := pick_checked h.1 (i := x%729) (by omega)
  rwa [Bool.and_eq_true] at z

theorem U_bound_step {c c' : ℕ} (hc : c%3 ≠ 0) (hr : (2*c')%729 = c%729) (x : ℕ) :
    1000000000 * U c' x + (if (x+c')%3 = 1 then 3*1709000051*A c' ((x+c')/3) else 0) ≤
      2709000051 * U c x := by
  have h := (steps (c := c') (by omega) x).1
  have h₁ : U (c'%729) (x%729) = U c' x := U_congr (by omega) (by omega)
  have h₂ : U (2*(c'%729)) (x%729) = U c x := U_congr (by omega) (by omega)
  have h₃ : A (c'%729) ((x%729 + c'%729)/3) = A c' ((x+c')/3) :=
    A_congr (by omega) (by omega)
  rwa [checkU, Nat.ble_eq, h₁, h₂, h₃, show (x%729 + c'%729)%3 = (x+c')%3 by omega] at h

theorem W_bound_step {c : ℕ} (hc : c%3 ≠ 0) (x : ℕ) :
    1709000051 * U (2*c) (2*x) + 1000000000 * W (2*c) (2*x) ≤ 2709000051 * W c x := by
  have h := (steps (c := 2*c) (by omega) (2*x)).2
  have h₁ : W (365*(2*c%729)) (365*(2*x%729)) = W c x := W_congr (by omega) (by omega)
  have h₂ : W (2*c%729) (2*x%729) = W (2*c) (2*x) := W_congr (by omega) (by omega)
  rw [Nat.ble_eq, raw, Nat.mod_mod, Nat.mod_mod, h₁, h₂] at h
  rw [U, raw, h₁, h₂]
  omega

theorem square_bound {c : ℕ} (hc : c%3 ≠ 0) (x : ℕ) :
    100000 * (W c x ^ 2 + W c (x+243) ^ 2 + W c (x+486) ^ 2) ≤ 3*101865 * A c x ^ 2 := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hx : x < 243
    · have h := check_mod hc
      rw [checkRow, Bool.and_eq_true] at h
      have h' := pick_checked h.2 hx
      have h₁ (y : ℕ) : W (c%729) y = W c y := W_congr (by omega) rfl
      have h₂ : A (c%729) x = A c x := A_congr (by omega) rfl
      rwa [checkSquare, Nat.ble_eq, h₁, h₁, h₁, h₂] at h'
    · have h := ih (x-243) (by omega)
      have h₁ : W c (x-243) = W c (x+486) := W_congr rfl (by omega)
      have h₂ : A c (x-243) = A c x := A_congr rfl (by omega)
      rw [h₁, h₂, show x-243+243=x by omega, show x-243+486=x+243 by omega,
        Nat.add_assoc, Nat.add_comm (W c (x+486) ^ 2)] at h
      exact h

end Collatz.Trit
