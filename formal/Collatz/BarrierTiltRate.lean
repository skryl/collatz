import Collatz.BarrierTilt

/-!
# Cost of one atypical segment

The full-word tilt uses the slope 20/41 of the adaptive parity count.
An additional tilt of slope 1/15 on a segment of length at most
`973 * m` pays for both the initial tolerance and a geometric gain.
All numerical comparisons are rational.
-/

namespace Collatz.Barrier

open Finset

theorem global_price {a b : ℝ} (ha : 0 < a) (ha' : 3^20 ≤ a^41)
    (hb : 0 < b) (hb' : b^41 ≤ 2^20) {k m t : ℕ}
    (h : 2^k ≤ 3^t * 2^(3*m/5)) :
    b^k ≤ (123/100:ℝ)^m * a^t := by
  have hr : (2:ℝ)^k ≤ 3^t * 2^(3*m/5) := by exact_mod_cast h
  apply le_of_pow_le_pow_left₀ (by decide : 41 ≠ (0:ℕ)) (by positivity)
  calc
    _ = (b^41)^k := by rw [← pow_mul, Nat.mul_comm, pow_mul]
    _ ≤ ((2:ℝ)^20)^k := pow_le_pow_left₀ (by positivity) hb' _
    _ = ((2:ℝ)^k)^20 := by rw [← pow_mul, Nat.mul_comm, pow_mul]
    _ ≤ (3^t * (2:ℝ)^(3*m/5))^20 := pow_le_pow_left₀ (by positivity) hr _
    _ = (2:ℝ)^(3*m/5*20) * (3^20)^t := by
      rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm t, pow_mul (3:ℝ), mul_comm]
    _ ≤ (2:ℝ)^(12*m) * (a^41)^t :=
      mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega))
        (pow_le_pow_left₀ (by norm_num) ha' _) (by positivity) (by positivity)
    _ ≤ ((123/100:ℝ)^41)^m * (a^41)^t := by
      rw [pow_mul]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
        (by positivity)
    _ = _ := by
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm 41,
        Nat.mul_comm 41]

private theorem local_price {c d : ℝ} (hc : 0 < c) (hc' : 3 ≤ c^15)
    (hd : 0 < d) (hd' : d^15 ≤ 2) {v m t : ℕ}
    (h : 2^(v+26*m) < 3^t) :
    d^(v+26*m) ≤ c^t := by
  have hr : (2:ℝ)^(v+26*m) ≤ 3^t := by exact_mod_cast h.le
  apply le_of_pow_le_pow_left₀ (by decide : 15 ≠ (0:ℕ)) (by positivity)
  calc
    _ = (d^15)^(v+26*m) := by rw [← pow_mul, Nat.mul_comm, pow_mul]
    _ ≤ (2:ℝ)^(v+26*m) := pow_le_pow_left₀ (by positivity) hd' _
    _ ≤ (3:ℝ)^t := hr
    _ ≤ (c^15)^t := pow_le_pow_left₀ (by norm_num) hc' _
    _ = _ := by rw [← pow_mul, Nat.mul_comm, pow_mul]

private theorem tilted_card (k m i v : ℕ) (hi : i + v ≤ k)
    (S : Finset ℕ) (hS : ∀ x ∈ S, 1 ≤ x ∧ x ≤ 2^k)
    (hg : ∀ x ∈ S, 2^k ≤ 3^oddInputs k x * 2^(3*m/5))
    (hl : ∀ x ∈ S, 2^(v+26*m) < 3^oddInputs v (shortcut^[i] x))
    {a b c d : ℝ} (ha : 0 < a) (ha' : 3^20 ≤ a^41) (hb : 0 < b) (hb' : b^41 ≤ 2^20)
    (hc : 0 < c) (hc' : 3 ≤ c^15) (hd : 0 < d) (hd' : d^15 ≤ 2) :
    (S.card : ℝ) ≤ ((1+a)/b)^k * ((1+a*c)/((1+a)*d))^v * ((123/100)/d^26)^m := by
  have hw : (S.card : ℝ) * (b^k * d^(v+26*m)) ≤
      (123/100:ℝ)^m * ((1+a)^k * ((1+a*c)/(1+a))^v) := by
    calc
      _ = ∑ _x ∈ S, b^k * d^(v+26*m) := by simp
      _ ≤ ∑ x ∈ S, (123/100:ℝ)^m * (a^oddInputs k x * c^oddInputs v (shortcut^[i] x)) := by
        apply sum_le_sum
        intro x hx
        rw [← mul_assoc]
        exact mul_le_mul (global_price ha ha' hb hb' (hg x hx))
          (local_price hc hc' hd hd' (hl x hx)) (by positivity) (by positivity)
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (segment_weight k i v hi S hS a c ha.le hc.le)
          (by positivity)
  refine ((le_div_iff₀ (by positivity)).mpr hw).trans_eq ?_
  rw [div_pow (123/100:ℝ) (d^26), div_pow, div_pow, div_pow, div_pow, mul_pow, pow_add, pow_mul]
  field_simp


private theorem segment_cost {r d : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1000616 / 1000000)
    (hd : 0 < d) (hd' : 332/100 ≤ d^26) {v m : ℕ} (hv : v ≤ 973 * m) :
    r^v * ((123/100)/d^26)^m ≤ (69/100:ℝ)^m := by
  let t := (1000616/1000000:ℝ)
  have ht : t^973 ≤ 183/100 := by
    have h₁ : t^7 ≤ 100435/100000 := by unfold t; norm_num
    rw [show 973 = 7 * 139 by decide, pow_mul]
    exact (pow_le_pow_left₀ (by unfold t; positivity) h₁ 139).trans (by norm_num)
  calc
    _ ≤ t^(973*m) * ((123/100)/d^26)^m := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (pow_le_pow_left₀ hr hr' _).trans (pow_le_pow_right₀ (by norm_num) hv)
    _ = (t^973 * ((123/100)/d^26))^m := by rw [pow_mul, mul_pow]
    _ ≤ _ := by
      apply pow_le_pow_left₀ (by unfold t; positivity)
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_right ht (by norm_num : (0:ℝ) ≤ 123/100)).trans
        ((by norm_num : (183/100:ℝ) * (123/100) ≤ (69/100)*(332/100)).trans
        (mul_le_mul_of_nonneg_left hd' (by norm_num)))

/-- The residual factor per scale is below the geometric goal even at
the largest ratio `k / m` used in the regular case. -/
theorem tilt_reserve : (69/100:ℝ) ≤ (999982/1000000:ℝ)^20200 := by
  have h₀ (n : ℕ) := one_add_mul_le_pow (show (-2:ℝ) ≤ -18/1000000 by norm_num) n
  have h₁ := h₀ 1000
  have h₂ := h₀ 200
  rw [show (1:ℝ) + -18/1000000 = 999982/1000000 by norm_num,
    show (1:ℝ) + (1000:ℕ) * (-18/1000000) = 491/500 by norm_num] at h₁
  rw [show (1:ℝ) + -18/1000000 = 999982/1000000 by norm_num,
    show (1:ℝ) + (200:ℕ) * (-18/1000000) = 2491/2500 by norm_num] at h₂
  rw [show 20200 = 1000*20+200 by decide, pow_add, pow_mul]
  exact (by norm_num : (69/100:ℝ) ≤ (491/500)^20 * (2491/2500)).trans
    (mul_le_mul (pow_le_pow_left₀ (by norm_num) h₁ _) h₂ (by norm_num) (by positivity))

private theorem geometric_gain {z : ℝ} (hz : 0 < z) (hz' : z ≤ 2 * (9659066/10000000:ℝ))
    {k m : ℕ} (hk : k < 20000 * (m+1)) :
    z^k * (69/100:ℝ)^m ≤ 2 * (2 * (9658893/10000000:ℝ))^k := by
  let r := (999982/1000000:ℝ)
  have hr : (69/100:ℝ) ≤ r^20000 :=
    tilt_reserve.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by decide))
  have h₀ : (69/100:ℝ)^m ≤ 2 * r^k := by
    calc
      _ ≤ 2 * (69/100:ℝ)^(m+1) := by rw [pow_succ]; linarith [show (0:ℝ) ≤ (69/100)^m by positivity]
      _ ≤ 2 * (r^20000)^(m+1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hr _) (by norm_num)
      _ ≤ _ := by
        rw [← pow_mul]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one
          (by unfold r; norm_num) (by unfold r; norm_num) hk.le) (by norm_num)
  calc
    _ ≤ z^k * (2*r^k) := mul_le_mul_of_nonneg_left h₀ (by positivity)
    _ = 2 * (z*r)^k := by rw [mul_pow, mul_left_comm]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply pow_le_pow_left₀ (by unfold r; positivity)
      unfold r
      linarith only [hz']


/-- For fixed segment position and length, the second tilt already gives
a slightly stronger exponential rate than required after taking a union. -/
theorem segment_card (k m i v : ℕ) (hk : k < 20000 * (m+1)) (hi : i+v ≤ k)
    (hv : v ≤ 973*m) (S : Finset ℕ) (hS : ∀ x ∈ S, 1 ≤ x ∧ x ≤ 2^k)
    (hg : ∀ x ∈ S, 2^k ≤ 3^oddInputs k x * 2^(3*m/5))
    (hl : ∀ x ∈ S, 2^(v+26*m) < 3^oddInputs v (shortcut^[i] x)) :
    (S.card : ℝ) ≤ 2 * (2 * (9658893/10000000:ℝ))^k := by
  let a : ℝ := 1709000051 / 1000000000
  let b : ℝ := 1402309577 / 1000000000
  let c : ℝ := 1075989625 / 1000000000
  let d : ℝ := 1047294122 / 1000000000
  have ha : 0 < a := by unfold a; norm_num
  have hb : 0 < b := by unfold b; norm_num
  have hc : 0 < c := by unfold c; norm_num
  have hd : 0 < d := by unfold d; norm_num
  have hw := tilted_card k m i v hi S hS hg hl ha (by unfold a; norm_num)
    hb (by unfold b; norm_num) hc (by unfold c; norm_num) hd (by unfold d; norm_num)
  have ht := segment_cost (show 0 ≤ (1+a*c)/((1+a)*d) by positivity)
    (by unfold a c d; norm_num) hd (by unfold d; norm_num) hv
  rw [mul_assoc] at hw
  exact hw.trans ((mul_le_mul_of_nonneg_left ht (by positivity)).trans
    (geometric_gain (by positivity) (by unfold a b; norm_num) hk))

end Collatz.Barrier
