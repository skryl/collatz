import Collatz.TritTable

/-!
# Finite trit inequalities

Each chunk verifies six unit rows. We split the certificate into three
kernel reductions to limit the peak memory of the reduction caches.
-/

namespace Collatz.Trit

set_option maxHeartbeats 10000000 in
private theorem block₀ : all 9 chunk = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem block₁ : all 9 (fun i => chunk (i+9)) = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem block₂ : all 9 (fun i => chunk (i+18)) = true := by decide +kernel

private theorem specialize {n : ℕ} {f : ℕ → Bool} (h : all n f = true)
    {i : ℕ} (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [show all (n+1) f = (all n f && f n) from rfl, Bool.and_eq_true] at h
    rcases eq_or_ne i n with e | e
    · simpa only [e] using h.2
    · exact ih h.1 (by omega)

private theorem checked {i : ℕ} (hi : i < 27) : chunk i = true := by
  by_cases h₀ : i < 9
  · exact specialize block₀ h₀
  by_cases h₁ : i < 18
  · have h := specialize block₁ (i := i-9) (by omega)
    rwa [show i-9+9=i by omega] at h
  · have h := specialize block₂ (i := i-18) (by omega)
    rwa [show i-18+18=i by omega] at h

private theorem check_mod {c : ℕ} (hc : c%3 ≠ 0) :
    checkRow (c%243) = true := by
  have h := checked (i := c%243/9) (by omega)
  unfold chunk at h
  have e := specialize h (i := c%9/3) (by omega)
  rw [Bool.and_eq_true] at e
  rcases show c%243 = 9*(c%243/9)+3*(c%9/3)+1 ∨
      c%243 = 9*(c%243/9)+3*(c%9/3)+2 by omega with h₁ | h₂
  · rw [h₁]
    exact e.1
  · rw [h₂]
    exact e.2

theorem A_bound (c x : ℕ) : 1 ≤ A c x ∧ A c x ≤ 10^10 := by
  unfold A
  omega

theorem A_congr {c x c' x' : ℕ} (hc : c%81 = c'%81) (hx : x%81 = x'%81) :
    A c x = A c' x' := by
  unfold A
  rw [hc, hx]

theorem U_bound (c x : ℕ) : 1 ≤ U c x ∧ U c x ≤ 10^10 := by
  unfold U
  omega

theorem U_congr {c x c' x' : ℕ} (hc : c%243 = c'%243) (hx : x%243 = x'%243) :
    U c x = U c' x' := by
  unfold U
  rw [hc, hx]

theorem W_bound (c x : ℕ) : 1 ≤ W c x ∧ W c x ≤ 10^10 := by
  unfold W
  omega

theorem W_congr {c x c' x' : ℕ} (hc : c%243 = c'%243) (hx : x%243 = x'%243) :
    W c x = W c' x' := by
  unfold W
  rw [hc, hx]

private theorem steps {c : ℕ} (hc : c%3 ≠ 0) (x : ℕ) :
    checkU (c%243) (x%243) = true ∧ checkW (c%243) (x%243) = true := by
  have h := check_mod hc
  rw [checkRow, Bool.and_eq_true] at h
  have z := specialize h.1 (i := x%243) (by omega)
  rwa [Bool.and_eq_true] at z

theorem U_bound_step {c c' : ℕ} (hc : c%3 ≠ 0) (hr : (2*c')%243 = c%243) (x : ℕ) :
    1000000000 * U c' x + (if (x+c')%3 = 1 then 3*1709000051*A c' ((x+c')/3) else 0) ≤
      2709000051 * U c x := by
  have h := (steps (c := c') (by omega) x).1
  have h₁ : U (c'%243) (x%243) = U c' x := U_congr (by omega) (by omega)
  have h₂ : U (2*(c'%243)) (x%243) = U c x := U_congr (by omega) (by omega)
  have h₃ : A (c'%243) ((x%243 + c'%243)/3) = A c' ((x+c')/3) :=
    A_congr (by omega) (by omega)
  rwa [checkU, Nat.ble_eq, h₁, h₂, h₃, show (x%243 + c'%243)%3 = (x+c')%3 by omega] at h

theorem W_bound_step {c : ℕ} (hc : c%3 ≠ 0) (x : ℕ) :
    1709000051 * U (2*c) (2*x) + 1000000000 * W (2*c) (2*x) ≤ 2709000051 * W c x := by
  have h := (steps hc x).2
  have h₁ : U (2*(c%243)) (2*(x%243)) = U (2*c) (2*x) := U_congr (by omega) (by omega)
  have h₂ : W (2*(c%243)) (2*(x%243)) = W (2*c) (2*x) := W_congr (by omega) (by omega)
  have h₃ : W (c%243) (x%243) = W c x := W_congr (by omega) (by omega)
  rwa [checkW, Nat.ble_eq, h₁, h₂, h₃] at h

theorem square_bound {c : ℕ} (hc : c%3 ≠ 0) (x : ℕ) :
    100000 * (W c x ^ 2 + W c (x+81) ^ 2 + W c (x+162) ^ 2) ≤ 3*103026 * A c x ^ 2 := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hx : x < 81
    · have h := check_mod hc
      rw [checkRow, Bool.and_eq_true] at h
      have h' := specialize h.2 hx
      have h₁ (y : ℕ) : W (c%243) y = W c y := W_congr (by omega) rfl
      have h₂ : A (c%243) x = A c x := A_congr (by omega) rfl
      rwa [checkSquare, Nat.ble_eq, h₁, h₁, h₁, h₂] at h'
    · have h := ih (x-81) (by omega)
      have h₁ : W c (x-81) = W c (x+162) := W_congr rfl (by omega)
      have h₂ : A c (x-81) = A c x := A_congr rfl (by omega)
      rw [h₁, h₂, show x-81+81=x by omega, show x-81+162=x+81 by omega,
        Nat.add_assoc, Nat.add_comm (W c (x+162) ^ 2)] at h
      exact h

end Collatz.Trit
