import Collatz.Passage

/-!
# A telescoping error budget for finite passage

The block length is a fixed fraction of the current binary rank.
Decreasing the rank by even one makes the increment of the inverse
power large enough to absorb a comparison error of one higher order.
-/

namespace Collatz.Passage

private theorem inverse_power_gap (a : ℕ) (ha : 0 < a) (D x y : ℝ) (hD : 0 ≤ D)
    (hy : 0 < y) (hstep : y + 1 ≤ x) :
    D / x^(a+1) ≤ D / y^a - D / x^a := by
  have hx : 0 < x := by linarith
  have hp : y^a * (x+1) ≤ x^(a+1) := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    have hxy : y * (x+1) ≤ x * x := by
      nlinarith only [hstep, mul_le_mul_of_nonneg_right hstep hx.le]
    rw [pow_succ x, pow_succ x, pow_succ y, mul_assoc, mul_assoc]
    exact mul_le_mul (pow_le_pow_left₀ hy.le (by linarith : y ≤ x) n) hxy
      (by positivity) (by positivity)
  rw [le_sub_iff_add_le]
  calc
    _ = D * (x+1) / x^(a+1) := by rw [pow_succ]; field_simp; ring
    _ ≤ D / y^a := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      rw [mul_assoc, mul_comm (x+1)]
      exact mul_le_mul_of_nonneg_left hp hD

/-- Choose a block meeting both the available room above rank `V`
and the required inverse-power comparison. -/
theorem budget (a c k₀ : ℕ) (ha : 0 < a) (C : ℝ) (hc : 0 ≤ C) :
    ∃ D : ℝ, 0 ≤ D ∧ ∃ V₀ : ℕ, ∀ V ≥ V₀, ∀ x : ℕ, 2*V < x → ∃ k : ℕ,
      32 ≤ k ∧ k₀ ≤ k ∧ V + c*k + 2*k + 1 ≤ x ∧ V ≤ x-k/32 ∧
      C / (k:ℝ)^(a+1) ≤ D / ((x-k/32 : ℕ):ℝ)^a - D / (x:ℝ)^a := by
  let b := 4 * (c+2)
  have hb : 0 < b := by unfold b; positivity
  let D := C * ((2*b : ℕ):ℝ)^(a+1)
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨D, hD, (32+k₀)*b, ?_⟩
  intro V hV x hx
  let k := x / b
  have hk : 32+k₀ ≤ k := (Nat.le_div_iff_mul_le hb).mpr (by omega)
  have hkpos : 0 < k := by omega
  have hxpos : 0 < x := by omega
  have hfit : 4 * (c*k + 2*k) ≤ x := by
    rw [show 4 * (c*k + 2*k) = b*k by unfold b; ring]
    exact Nat.mul_div_le x b
  have hsize : x ≤ (2*b)*k := by
    calc
      x ≤ b * (k+1) := (Nat.lt_mul_div_succ x hb).le
      _ ≤ b * (2*k) := Nat.mul_le_mul_left b (by omega)
      _ = (2*b)*k := by ac_rfl
  refine ⟨k, by omega, by omega, by omega, by omega, ?_⟩
  have hy : 0 < ((x-k/32 : ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have hstep : ((x-k/32 : ℕ):ℝ) + 1 ≤ x := by
    exact_mod_cast (show x-k/32+1 ≤ x by omega)
  apply le_trans _ (inverse_power_gap a ha D x _ hD hy hstep)
  unfold D
  rw [div_le_div_iff₀ (by positivity) (by positivity), mul_assoc, ← mul_pow]
  apply mul_le_mul_of_nonneg_left _ hc
  apply pow_le_pow_left₀ (Nat.cast_nonneg x)
  exact_mod_cast hsize

end Collatz.Passage
