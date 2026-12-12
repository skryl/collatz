import Collatz.BarrierTiltRate

/-!
# From the weighted fourth moment to a regular shape count

Use the two growth conditions at the end of the prefix and the end of the
full word. Squaring each and multiplying cancels the residual dependence on
the number of odd entries in the final block. The remaining rate comparison
uses only rational arithmetic.
-/

namespace Collatz.Barrier

private theorem remove_weights {k m t e : ℕ} {C a b u : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (ht : b^k ≤ (123/100:ℝ)^m * a^t) (he : b^(k+1000*m) ≤ (123/100:ℝ)^m * a^(t+e))
    (hw : (C * a^(t+e))^4 ≤ (2:ℝ)^(29*m) * u^(2*(973*m)) *
      (1+a)^(4*k+2*(1000*m)) * (a^e)^2) :
    C^4 ≤ (((1+a)/b)^k)^4 *
      ((123/100:ℝ)^4 * 2^29 * u^1946 * ((1+a)/b)^2000)^m := by
  let v := 4*k+2*(1000*m)
  have hp : b^v = (b^k)^2 * (b^(k+1000*m))^2 := by
    rw [← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    unfold v
    omega
  have h₀ : C^4 * b^v ≤ ((123/100:ℝ)^m)^4 * (2:ℝ)^(29*m) * u^(2*(973*m)) * (1+a)^v := by
    apply le_of_mul_le_mul_right _ (show 0 < (a^e)^2 by positivity)
    calc
      _ = C^4 * ((b^k)^2 * (b^(k+1000*m))^2) * (a^e)^2 := by rw [hp]
      _ ≤ C^4 * (((123/100:ℝ)^m * a^t)^2 * ((123/100:ℝ)^m * a^(t+e))^2) * (a^e)^2 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul (pow_le_pow_left₀ (by positivity) ht _)
          (pow_le_pow_left₀ (by positivity) he _) (by positivity) (by positivity)
      _ = ((123/100:ℝ)^m)^4 * (C * a^(t+e))^4 := by rw [pow_add]; ring
      _ ≤ ((123/100:ℝ)^m)^4 * ((2:ℝ)^(29*m) * u^(2*(973*m)) * (1+a)^v * (a^e)^2) :=
        mul_le_mul_of_nonneg_left hw (by positivity)
      _ = _ := by
        simp only [mul_assoc]
  calc
    _ ≤ ((123/100:ℝ)^m)^4 * (2:ℝ)^(29*m) * u^(2*(973*m)) * (1+a)^v / b^v :=
      (le_div_iff₀ (by positivity)).mpr h₀
    _ = ((123/100:ℝ)^m)^4 * (2:ℝ)^(29*m) * u^(2*(973*m)) * ((1+a)/b)^v := by
      rw [div_pow (1+a) b, mul_div_assoc]
    _ = _ := by
      generalize (1+a)/b = z
      rw [show v = k*4 + 2000*m by unfold v; omega, pow_add z, pow_mul z k, pow_mul z 2000,
        show 2*(973*m) = 1946*m by omega, pow_mul u, pow_mul (2:ℝ) 29,
        pow_right_comm (123/100:ℝ) m 4]
      simp only [mul_pow, mul_comm, mul_left_comm, mul_assoc]

private theorem bracket {z : ℝ} (hz : 0 < z) (hz' : z ≤ 19318132/10000000) :
    (123/100:ℝ)^4 * 2^29 * (5024/10000:ℝ)^1946 * z^2000 ≤ (69/100:ℝ)^4 := by
  let u := (5024/10000:ℝ)
  have hu : 0 < u := by unfold u; positivity
  have h₁ : u^122 * z^125 ≤ 189/1000 := by
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz.le hz' 125)
      (by positivity : 0 ≤ u^122)).trans (by unfold u; norm_num)
  have h₂ : u^1946 * z^2000 ≤ 64 * (u^122 * z^125)^16 := by
    rw [mul_pow, ← pow_mul, ← pow_mul]
    change u^1946 * z^2000 ≤ 64 * (u^1952 * z^2000)
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [show 1952 = 1946+6 by decide, pow_add]
    calc
      _ = u^1946 * 1 := by rw [mul_one]
      _ ≤ u^1946 * (64*u^6) :=
        mul_le_mul_of_nonneg_left (by unfold u; norm_num) (by positivity)
      _ = _ := by rw [mul_left_comm]
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) h₁ 16) (by norm_num))
  rw [mul_assoc _ _ (z^2000)]
  exact (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ (123/100:ℝ)^4 * 2^29)).trans
    (by norm_num)

private theorem rate_comparison {k m : ℕ} {C z : ℝ}
    (hc : 0 ≤ C) (hz : 0 < z) (hz' : z ≤ 19318132/10000000)
    (hm : 100 ≤ m) (hk : k < 20000*(m+1))
    (h : C^4 ≤ (z^k)^4 *
      ((123/100:ℝ)^4 * 2^29 * (5024/10000:ℝ)^1946 * z^2000)^m) :
    C ≤ 2^k * (9658893/10000000:ℝ)^k := by
  have h₂ := bracket hz hz'
  have h₃ : C ≤ z^k * (69/100:ℝ)^m := by
    apply (pow_le_pow_iff_left₀ hc (by positivity) (by decide : 4 ≠ (0:ℕ))).mp
    rw [mul_pow, ← pow_mul (69/100:ℝ), Nat.mul_comm m, pow_mul (69/100:ℝ)]
    exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₂ _)
      (by positivity))
  let r := (999982/1000000:ℝ)
  have hr : (69/100:ℝ) ≤ r^20200 := tilt_reserve
  have hs : (69/100:ℝ)^m ≤ r^k := by
    apply (pow_le_pow_left₀ (by norm_num) hr m).trans
    rw [← pow_mul]
    exact pow_le_pow_of_le_one (by unfold r; norm_num) (by unfold r; norm_num) (by omega)
  calc
    _ ≤ z^k * r^k := h₃.trans (mul_le_mul_of_nonneg_left hs (by positivity))
    _ ≤ _ := by
      rw [← mul_pow, ← mul_pow]
      apply pow_le_pow_left₀ (by unfold r; positivity)
      unfold r
      linarith only [hz']

/-- The two growth tests remove the weights in the regular shape estimate.
The result still has slack for polynomially many shapes. -/
theorem regular_rate {k m t e : ℕ} {C : ℝ}
    (hm : 100 ≤ m) (_hk : 20000*m ≤ k) (hk' : k < 20000*(m+1)) (hc : 0 ≤ C)
    (ht : 2^k ≤ 3^t * 2^(3*m/5)) (he : 2^(k+1000*m) ≤ 3^(t+e) * 2^(3*m/5))
    (hw : (C * (1709000051/1000000000:ℝ)^(t+e))^4 ≤
      (2:ℝ)^(29*m) * (5024/10000:ℝ)^(2*(973*m)) *
      (1+(1709000051/1000000000:ℝ))^(4*k+2*(1000*m)) *
      ((1709000051/1000000000:ℝ)^e)^2) :
    C ≤ 2^k * (9658893/10000000:ℝ)^k := by
  let a : ℝ := 1709000051 / 1000000000
  let b : ℝ := 1402309577 / 1000000000
  have ha : 0 < a := by unfold a; norm_num
  have hb : 0 < b := by unfold b; norm_num
  have ha' : 3^20 ≤ a^41 := by unfold a; norm_num
  have hb' : b^41 ≤ 2^20 := by unfold b; norm_num
  have h := remove_weights ha hb (global_price ha ha' hb hb' ht)
    (global_price ha ha' hb hb' he) hw
  exact rate_comparison hc (by positivity) (by unfold a b; norm_num) hm hk' h

end Collatz.Barrier
