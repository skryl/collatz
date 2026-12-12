import Collatz.CutResidual

/-!
# Two infinite families of unavoidable shared endpoints
-/

namespace Collatz.Cut

open Finset Function Filter
open scoped Classical

open Carry

private theorem cycle_laps {z : ℕ} (hz : z = 1 ∨ z = 2) (t : ℕ) :
    shortcut^[2*t] z = z ∧ oddInputs (2*t) z = t := by
  induction t with
  | zero => simp [oddInputs]
  | succ t ih =>
    have hh : shortcut^[2] z = z ∧ oddInputs 2 z = 1 := by
      rcases hz with rfl | rfl <;> exact ⟨rfl,rfl⟩
    rw [Nat.mul_succ,oddInputs_add_steps,ih.1,ih.2,hh.2,iterate_add_apply,hh.1,ih.1]
    exact ⟨rfl,rfl⟩

private theorem cycle_power {d m r l : ℕ}
    (hi : 2^(d+r)+m ≡ 3^d*2 [MOD 3^d*9]) (hl : 2^(2*l) ≡ 1 [MOD 3^d*9])
    (j : ℕ) :
    ∃ y : ℕ, y%9 = 2 ∧ 3^d*y = 2^(d+(r+2*(l*j)))+m := by
  let n := r+2*(l*j)
  have h₁ : 2^(d+n)+m ≡ 3^d*2 [MOD 3^d*9] := by
    apply Nat.ModEq.trans _ hi
    apply Nat.ModEq.add_right
    dsimp only [n]
    rw [← add_assoc,pow_add,← mul_assoc 2 l, pow_mul]
    simpa using (hl.pow j).mul_left (2^(d+r))
  let y := (2^(d+n)+m)/3^d
  have he : 3^d*y = 2^(d+n)+m := by
    have h₂ := h₁.of_dvd (dvd_mul_right (3^d) 9)
    apply Nat.mul_div_cancel'
    apply Nat.dvd_of_mod_eq_zero
    simpa [Nat.ModEq] using h₂
  refine ⟨y,?_,he⟩
  rw [← he] at h₁
  exact Nat.ModEq.mul_left_cancel' (by positivity : 3^d ≠ 0) h₁

theorem cycle_family {κ b : ℝ} (hκ : 1 < κ) (hent : entropy κ = Real.log 3)
    (hb : κ < b) {d m r x z u l : ℕ} (hm : 0 < m) (hu : 2*m < 3^d)
    (hx : m+3^d = 2^d*(x+1)) (hz : z = 1 ∨ z = 2)
    (hs : shortcut^[r] x = z) (ho : oddInputs r x = u)
    (hi : 2^(d+r)+m ≡ 3^d*2 [MOD 3^d*9]) (hl : 2^(2*l) ≡ 1 [MOD 3^d*9]) :
    ∃ D : ℕ, ∀ j a k : ℕ, d < a → b*a+D+2*(l:ℝ)*j ≤ (k:ℝ) →
      Observed a k (u+l*j) z := by
  obtain ⟨C,L,h⟩ := inverse_budget hκ hent hb
  refine ⟨C+reserve L d+d+stepSize d+r,?_⟩
  intro j a k ha hk
  obtain ⟨y,hy,he⟩ := cycle_power hi hl j
  let n := r+2*(l*j)
  have hp := recover_endpoint (by linarith : 0 < b) h hm hu hx (r:=n) (h:=0)
    (Nat.zero_le _) hy he a k ha (by unfold n; push_cast at hk ⊢; linarith)
  have hstep : shortcut^[n] x = z := by
    rw [show n = 2*(l*j)+r by unfold n; omega,iterate_add_apply,hs,(cycle_laps hz _).1]
  have hodd : oddInputs n x = u+l*j := by
    unfold n
    rw [oddInputs_add_steps,hs,ho,(cycle_laps hz _).2]
  rw [Nat.add_zero n,hstep,hodd] at hp
  exact hp

theorem family_one {κ b : ℝ} (hκ : 1 < κ) (he : entropy κ = Real.log 3) (hb : κ < b) :
    ∃ D : ℕ, ∀ j a k : ℕ, 1 < a → b*a+D+2*(9:ℝ)*j ≤ (k:ℝ) →
      Observed a k (2+9*j) 1 := by
  apply cycle_family hκ he hb (d:=1) (m:=1) (r:=4) (x:=1) <;> decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
theorem family_two {κ b : ℝ} (hκ : 1 < κ) (he : entropy κ = Real.log 3) (hb : κ < b) :
    ∃ D : ℕ, ∀ j a k : ℕ, 5 < a → b*a+D+2*(729:ℝ)*j ≤ (k:ℝ) →
      Observed a k (123+729*j) 2 := by
  apply cycle_family hκ he hb (d:=5) (m:=13) (r:=246) (x:=7) <;> decide +kernel

end Collatz.Cut
