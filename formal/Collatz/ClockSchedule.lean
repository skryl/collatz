import Collatz.ClockBudget
import Collatz.ClockStep
import Collatz.PassagePower

/-!
# Choosing comparison lengths for a Gaussian clock
-/

namespace Collatz.Clock

open Finset Filter Topology Collatz.Passage
open scoped Classical


/-- A fixed proportion of the current rank can be spent on the
clock step, uniformly above the terminal range. -/
private theorem choice (c k₀ : ℕ) :
    ∃ A V₀ : ℕ, 1 < A ∧ ∀ V ≥ V₀, ∀ x : ℕ, 2*V < x →
      ∃ k : ℕ, 128 ≤ k ∧ k₀ ≤ k ∧ V+c*k+2*k+1 ≤ x ∧ x ≤ A*k := by
  let b := 4 * (c+2)
  have hb : 0 < b := by unfold b; positivity
  refine ⟨2*b, (128+k₀)*b, by omega, ?_⟩
  intro V hV x hx
  let k := x / b
  have hk : 128+k₀ ≤ k := (Nat.le_div_iff_mul_le hb).mpr (by omega)
  have hf : 4 * (c*k + 2*k) ≤ x := by
    rw [show 4 * (c*k + 2*k) = b*k by unfold b; ring]
    exact Nat.mul_div_le x b
  refine ⟨k, by omega, by omega, by omega, ?_⟩
  calc
    x ≤ b * (k+1) := (Nat.lt_mul_div_succ x hb).le
    _ ≤ b * (2*k) := Nat.mul_le_mul_left b (by omega)
    _ = (2*b)*k := by ac_rfl

private theorem shrink {A k x y : ℕ} (ha : 1 < A) (hk : 128 ≤ k)
    (hfit : 2*k ≤ x) (hx : x ≤ A*k) (hy : y ≤ x-k/32+1) :
    (y:ℝ) ≤ (1 - 1/(64*(A:ℝ)))*x := by
  have hp : 0 < (A:ℝ) := Nat.cast_pos.mpr (by omega)
  have hh : 64*y + k ≤ 64*x := by omega
  have hh' : 64*(y:ℝ) + k ≤ 64*(x:ℝ) := by exact_mod_cast hh
  have hx' : (x:ℝ) ≤ A*(k:ℝ) := by exact_mod_cast hx
  have ha' := mul_le_mul_of_nonneg_left hh' hp.le
  field_simp
  linarith only [ha', hx']

private theorem change_scale {P : ℝ} (hp : 0 ≤ P)
    {A k x : ℕ} (hk : 0 < k) (hx : 0 < x) (hl : x ≤ A*k) :
    P/k ≤ P*A/Real.sqrt x := by
  have h₁ : 1 ≤ (x:ℝ) := by exact_mod_cast hx
  have h₂ : Real.sqrt x ≤ (x:ℝ) := by
    apply (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)
    nlinarith
  rw [div_le_div_iff₀ (by positivity) (by positivity), mul_assoc]
  exact mul_le_mul_of_nonneg_left (h₂.trans (by exact_mod_cast hl)) hp

/-- The transfer, the poor slopes and the model approximation are all
paid for by a single telescoping difference in the reciprocal square root. -/
theorem clock_budget {C : ℝ} (hc : 0 < C) :
    ∃ D : ℝ, 0 < D ∧ ∃ V₀ : ℕ, ∀ V ≥ V₀, ∀ x : ℕ, 2*V < x →
      ∃ k t : ℕ, 128 ≤ k ∧ V+t+2*k+1 ≤ x ∧
      ∀ y : ℕ, 0 < y → y ≤ x-k/32+1 →
        3/(2:ℝ)^k + (∑ j ∈ range k, Digit.total t j) +
        (99/100:ℝ)^k + C/Real.sqrt x ≤ D/Real.sqrt y - D/Real.sqrt x := by
  obtain ⟨P,hp,k₀,hk₀⟩ := power_error 1
  let c : ℕ := 100^(10*(1+1))
  obtain ⟨A,V₀,ha,hv⟩ := choice c k₀
  have ha' : 1 < (A:ℝ) := by exact_mod_cast ha
  obtain ⟨D,hd,hD⟩ := sqrt_budget (by linarith : 1 < 64*(A:ℝ))
    (show 0 < P*A+C by positivity)
  refine ⟨D,hd,V₀,?_⟩
  intro V hV x hx
  obtain ⟨k,hk,hk',hf,hs⟩ := hv V hV x hx
  refine ⟨k,c*k,hk,hf,?_⟩
  intro y hy hy'
  have he := hk₀ k hk'
  rw [pow_one] at he
  apply le_trans _ (hD x y (by positivity) (shrink ha hk (by omega) hs hy'))
  rw [add_div]
  exact add_le_add_left (he.trans (change_scale hp (by omega) (by omega) hs)) _

end Collatz.Clock
