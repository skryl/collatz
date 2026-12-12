import Collatz.StrongTiltRate

/-!
# From the weighted fourth moment to a regular shape count

Use the two growth conditions at the end of the prefix and the end of the
full word. Squaring each and multiplying cancels the residual dependence on
the number of odd entries in the final block. The remaining rate comparison
uses only rational arithmetic.
-/

namespace Collatz.Barrier.Strong

private theorem remove_weights {k m t e : ℕ} {C a b u : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hm : 1000 ≤ m)
    (ht : b^k ≤ (1501/1000:ℝ)^m * a^t) (he : b^(k+1000*m) ≤ (1501/1000:ℝ)^m * a^(t+e))
    (hw : (C * a^(t+e))^4 ≤ (2:ℝ)^(79*m+m/2+2) * u^(2*(1000*m)) *
      (1+a)^(4*k+2*(1000*m)) * (a^e)^2) :
    C^4 ≤ (((1+a)/b)^k)^4 *
      ((1501/1000:ℝ)^4 * 2^79 * (143/100) * (u * ((1+a)/b))^2000)^m := by
  let v := 4*k+2*(1000*m)
  have hp : b^v = (b^k)^2 * (b^(k+1000*m))^2 := by
    rw [← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    unfold v
    omega
  have h₀ : C^4 * b^v ≤ ((1501/1000:ℝ)^m)^4 * (2:ℝ)^(79*m+m/2+2) * u^(2*(1000*m)) * (1+a)^v := by
    apply le_of_mul_le_mul_right _ (show 0 < (a^e)^2 by positivity)
    calc
      _ = C^4 * ((b^k)^2 * (b^(k+1000*m))^2) * (a^e)^2 := by rw [hp]
      _ ≤ C^4 * (((1501/1000:ℝ)^m * a^t)^2 * ((1501/1000:ℝ)^m * a^(t+e))^2) * (a^e)^2 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul (pow_le_pow_left₀ (by positivity) ht _)
          (pow_le_pow_left₀ (by positivity) he _) (by positivity) (by positivity)
      _ = ((1501/1000:ℝ)^m)^4 * (C * a^(t+e))^4 := by rw [pow_add]; ring
      _ ≤ ((1501/1000:ℝ)^m)^4 * ((2:ℝ)^(79*m+m/2+2) * u^(2*(1000*m)) * (1+a)^v * (a^e)^2) :=
        mul_le_mul_of_nonneg_left hw (by positivity)
      _ = _ := by
        simp only [mul_assoc]
  calc
    _ ≤ ((1501/1000:ℝ)^m)^4 * (2:ℝ)^(79*m+m/2+2) * u^(2*(1000*m)) * (1+a)^v / b^v :=
      (le_div_iff₀ (by positivity)).mpr h₀
    _ = ((1501/1000:ℝ)^m)^4 * (2:ℝ)^(79*m+m/2+2) * u^(2*(1000*m)) * ((1+a)/b)^v := by
      rw [div_pow (1+a) b, mul_div_assoc]
    _ ≤ _ := by
      have hl : (2:ℝ)^(m/2+2) ≤ (143/100:ℝ)^m := by
        apply le_of_pow_le_pow_left₀ (by decide : 100 ≠ (0:ℕ)) (by positivity)
        rw [← pow_mul, pow_right_comm (143/100:ℝ) m 100]
        exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
          (by omega : (m/2+2)*100 ≤ 51*m)).trans (by
          rw [pow_mul (2:ℝ) 51]
          exact pow_le_pow_left₀ (by norm_num) (by norm_num) _)
      generalize (1+a)/b = z
      rw [show v = k*4 + 2000*m by unfold v; omega, pow_add z, pow_mul z k, pow_mul z 2000,
        show 2*(1000*m) = 2000*m by omega, pow_mul u,
        Nat.add_assoc (79*m) (m/2) 2, pow_add (2:ℝ), pow_mul (2:ℝ) 79,
        pow_right_comm (1501/1000:ℝ) m 4]
      calc
        _ ≤ ((1501/1000:ℝ)^4)^m * (((2:ℝ)^79)^m * (143/100)^m) *
              (u^2000)^m * ((z^k)^4 * (z^2000)^m) := by
          gcongr
        _ = _ := by simp only [mul_pow, mul_comm, mul_left_comm, mul_assoc]

private theorem bracket {z : ℝ} (hz : 0 < z) (hz' : z ≤ 19318132/10000000) :
    (1501/1000:ℝ)^4 * 2^79 * (143/100) * ((5005/10000:ℝ) * z)^2000 ≤
      (71/1000:ℝ)^4 := by
  have h₁ : ((5005/10000:ℝ) * z)^100 ≤ 3443/100000 := by
    apply (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left hz' (by norm_num : (0:ℝ) ≤ 5005/10000)) _).trans
    norm_num
  rw [show 2000 = 100*20 by decide, pow_mul]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₁ 20)
    (by positivity : 0 ≤ (1501/1000:ℝ)^4 * 2^79 * (143/100))).trans (by norm_num)

private theorem regular_reserve : (71/1000:ℝ) ≤ (9998118/10000000:ℝ)^14014 := by
  have h := one_add_mul_le_pow (show (-2:ℝ) ≤ -1882/10000000 by norm_num) 14
  rw [show (1:ℝ) + -1882/10000000 = 9998118/10000000 by norm_num,
    show (1:ℝ) + (14:ℕ) * (-1882/10000000) = 9973652/10000000 by norm_num] at h
  have hh : (96628/100000:ℝ) ≤ ((9998118/10000000)^14)^13 :=
    (by norm_num : (96628/100000:ℝ) ≤ (9973652/10000000)^13).trans
      (pow_le_pow_left₀ (by norm_num) h _)
  rw [show 14014 = (14*13)*77 by decide, pow_mul, pow_mul]
  exact (by norm_num : (71/1000:ℝ) ≤ (96628/100000)^77).trans
    (pow_le_pow_left₀ (by norm_num) hh _)

private theorem rate_comparison {k m : ℕ} {C z : ℝ}
    (hc : 0 ≤ C) (hz : 0 < z) (hz' : z ≤ 19318132/10000000)
    (hm : 1000 ≤ m) (hk : k < 14000*(m+1))
    (h : C^4 ≤ (z^k)^4 *
      ((1501/1000:ℝ)^4 * 2^79 * (143/100) * ((5005/10000:ℝ) * z)^2000)^m) :
    C ≤ 2^k * (965725/1000000:ℝ)^k := by
  have h₂ := bracket hz hz'
  have h₃ : C ≤ z^k * (71/1000:ℝ)^m := by
    apply (pow_le_pow_iff_left₀ hc (by positivity) (by decide : 4 ≠ (0:ℕ))).mp
    rw [mul_pow, ← pow_mul (71/1000:ℝ), Nat.mul_comm m, pow_mul (71/1000:ℝ)]
    exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₂ _)
      (by positivity))
  let r := (9998118/10000000:ℝ)
  have hr : (71/1000:ℝ) ≤ r^14014 := regular_reserve
  have hs : (71/1000:ℝ)^m ≤ r^k := by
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
    (hm : 1000 ≤ m) (_hk : 14000*m ≤ k) (hk' : k < 14000*(m+1)) (hc : 0 ≤ C)
    (ht : 2^k ≤ 3^t * 2^(6*m/5)) (he : 2^(k+1000*m) ≤ 3^(t+e) * 2^(6*m/5))
    (hw : (C * (1709000051/1000000000:ℝ)^(t+e))^4 ≤
      (2:ℝ)^(79*m+m/2+2) * (5005/10000:ℝ)^(2*(1000*m)) *
      (1+(1709000051/1000000000:ℝ))^(4*k+2*(1000*m)) *
      ((1709000051/1000000000:ℝ)^e)^2) :
    C ≤ 2^k * (965725/1000000:ℝ)^k := by
  let a : ℝ := 1709000051 / 1000000000
  let b : ℝ := 1402309577 / 1000000000
  have ha : 0 < a := by unfold a; norm_num
  have hb : 0 < b := by unfold b; norm_num
  have ha' : 3^(5*4) ≤ a^41 := by unfold a; norm_num
  have hb' : b^41 ≤ 2^(5*4) := by unfold b; norm_num
  have h₀ := global_price 4 41 (by decide) ha ha' hb hb'
    (by norm_num : (0:ℝ) < 1501/1000) (by norm_num) ht
  have h₁ := global_price 4 41 (by decide) ha ha' hb hb'
    (by norm_num : (0:ℝ) < 1501/1000) (by norm_num) he
  have h := remove_weights ha hb hm h₀ h₁ hw
  exact rate_comparison hc (by positivity) (by unfold a b; norm_num) hm hk' h

end Collatz.Barrier.Strong
