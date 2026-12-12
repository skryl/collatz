import Collatz.StrongTilt

/-!
# Cost of disjoint segments of high combined growth

The full-word tilt uses the slope 17/36 in the atypical estimate.
An additional tilt of slope 1/9 on two disjoint segments of length at most
`1000 * m` each pays for both the initial tolerance and a geometric gain.
All numerical comparisons are rational.
-/

namespace Collatz.Barrier.Strong

open Finset

/-- Price the growth test at a rational tilt with slope `5*u/v`. The
regular and atypical cases use different slopes. -/
theorem global_price (u v : ℕ) (hv : v ≠ 0) {a b F : ℝ}
    (ha : 0 < a) (ha' : 3^(5*u) ≤ a^v) (hb : 0 < b) (hb' : b^v ≤ 2^(5*u))
    (hf : 0 < F) (hf' : 2^(6*u) ≤ F^v) {k m t : ℕ}
    (h : 2^k ≤ 3^t * 2^(6*m/5)) :
    b^k ≤ F^m * a^t := by
  have hr : (2:ℝ)^k ≤ 3^t * 2^(6*m/5) := by exact_mod_cast h
  apply le_of_pow_le_pow_left₀ hv (by positivity)
  calc
    _ = (b^v)^k := by rw [pow_right_comm]
    _ ≤ ((2:ℝ)^(5*u))^k := pow_le_pow_left₀ (by positivity) hb' _
    _ = ((2:ℝ)^k)^(5*u) := by rw [pow_right_comm]
    _ ≤ (3^t * (2:ℝ)^(6*m/5))^(5*u) := pow_le_pow_left₀ (by positivity) hr _
    _ = (2:ℝ)^(6*m/5*(5*u)) * (3^(5*u))^t := by
      rw [mul_pow, ← pow_mul (2:ℝ), pow_right_comm (3:ℝ), mul_comm]
    _ ≤ (2:ℝ)^(6*u*m) * (a^v)^t := by
      apply mul_le_mul _ (pow_le_pow_left₀ (by norm_num) ha' _) (by positivity) (by positivity)
      apply pow_le_pow_right₀ (by norm_num)
      rw [← Nat.mul_assoc, Nat.mul_right_comm 6 u m]
      exact Nat.mul_le_mul_right _ (by omega)
    _ ≤ (F^v)^m * (a^v)^t := by
      rw [pow_mul (2:ℝ) (6*u)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hf' _) (by positivity)
    _ = _ := by rw [mul_pow, pow_right_comm F, pow_right_comm a]

private theorem local_price {c d : ℝ} (hc : 0 < c) (hc' : 3 ≤ c^9)
    (hd : 0 < d) (hd' : d^9 ≤ 2) {v m t : ℕ}
    (h : 2^(v+78*m) < 3^t) :
    d^(v+78*m) ≤ c^t := by
  have hr : (2:ℝ)^(v+78*m) ≤ 3^t := by exact_mod_cast h.le
  apply le_of_pow_le_pow_left₀ (by decide : 9 ≠ (0:ℕ)) (by positivity)
  calc
    _ = (d^9)^(v+78*m) := by rw [← pow_mul, Nat.mul_comm, pow_mul]
    _ ≤ (2:ℝ)^(v+78*m) := pow_le_pow_left₀ (by positivity) hd' _
    _ ≤ (3:ℝ)^t := hr
    _ ≤ (c^9)^t := pow_le_pow_left₀ (by norm_num) hc' _
    _ = _ := by rw [← pow_mul, Nat.mul_comm, pow_mul]

private theorem tilted_card (k m i u j v : ℕ) (hi : i+u ≤ j) (hj : j+v ≤ k)
    (lo : ℕ) (S : Finset ℕ) (hS : ∀ x ∈ S, lo ≤ x ∧ x < lo+2^k)
    (hg : ∀ x ∈ S, 2^k ≤ 3^oddInputs k x * 2^(6*m/5))
    (hl : ∀ x ∈ S, 2^(u+v+78*m) < 3^(oddInputs u (shortcut^[i] x) + oddInputs v (shortcut^[j] x)))
    {a b c d : ℝ} (ha : 0 < a) (ha' : 3^(5*17) ≤ a^180) (hb : 0 < b) (hb' : b^180 ≤ 2^(5*17))
    (hc : 0 < c) (hc' : 3 ≤ c^9) (hd : 0 < d) (hd' : d^9 ≤ 2) :
    (S.card : ℝ) ≤ ((1+a)/b)^k * ((1+a*c)/((1+a)*d))^(u+v) * ((1482/1000)/d^78)^m := by
  have hw : (S.card : ℝ) * (b^k * d^(u+v+78*m)) ≤
      (1482/1000:ℝ)^m * ((1+a)^k * ((1+a*c)/(1+a))^(u+v)) := by
    calc
      _ = ∑ _x ∈ S, b^k * d^(u+v+78*m) := by simp
      _ ≤ ∑ x ∈ S, (1482/1000:ℝ)^m * (a^oddInputs k x * c^(oddInputs u (shortcut^[i] x) + oddInputs v (shortcut^[j] x))) := by
        apply sum_le_sum
        intro x hx
        rw [← mul_assoc]
        exact mul_le_mul (global_price 17 180 (by decide) ha ha' hb hb'
          (by norm_num : (0:ℝ) < 1482/1000) (by norm_num) (hg x hx))
          (local_price hc hc' hd hd' (hl x hx)) (by positivity) (by positivity)
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (segment_weight k i u j v hi hj lo S hS a c ha.le hc.le)
          (by positivity)
  refine ((le_div_iff₀ (by positivity)).mpr hw).trans_eq ?_
  rw [div_pow (1482/1000:ℝ) (d^78), div_pow, div_pow, div_pow, div_pow, mul_pow, pow_add d (u+v), pow_mul d 78]
  field_simp


private theorem segment_cost {r d : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1001229 / 1000000)
    (hd : 0 < d) (hd' : 406 ≤ d^78) {v m : ℕ} (hv : v ≤ 2000 * m) :
    r^v * ((1482/1000)/d^78)^m ≤ (43/1000:ℝ)^m := by
  let t := (1001229/1000000:ℝ)
  have ht : t^2000 ≤ 117/10 := by
    have h₁ : t^40 ≤ 10504/10000 := by unfold t; norm_num
    rw [show 2000 = 40 * 50 by decide, pow_mul]
    exact (pow_le_pow_left₀ (by unfold t; positivity) h₁ 50).trans (by norm_num)
  calc
    _ ≤ t^(2000*m) * ((1482/1000)/d^78)^m := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (pow_le_pow_left₀ hr hr' _).trans (pow_le_pow_right₀ (by norm_num) hv)
    _ = (t^2000 * ((1482/1000)/d^78))^m := by rw [pow_mul, mul_pow]
    _ ≤ _ := by
      apply pow_le_pow_left₀ (by unfold t; positivity)
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_right ht (by norm_num : (0:ℝ) ≤ 1482/1000)).trans
        ((by norm_num : (117/10:ℝ) * (1482/1000) ≤ (43/1000)*(406)).trans
        (mul_le_mul_of_nonneg_left hd' (by norm_num)))

private theorem tilt_reserve : (43/1000:ℝ) ≤ (9997765/10000000:ℝ)^14014 := by
  have h := one_add_mul_le_pow (show (-2:ℝ) ≤ -2235/10000000 by norm_num) 14
  rw [show (1:ℝ) + -2235/10000000 = 9997765/10000000 by norm_num,
    show (1:ℝ) + (14:ℕ) * (-2235/10000000) = 996871/1000000 by norm_num] at h
  have hh : (96007/100000:ℝ) ≤ ((9997765/10000000)^14)^13 :=
    (by norm_num : (96007/100000:ℝ) ≤ (996871/1000000)^13).trans
      (pow_le_pow_left₀ (by norm_num) h _)
  rw [show 14014 = (14*13)*77 by decide, pow_mul, pow_mul]
  exact (by norm_num : (43/1000:ℝ) ≤ (96007/100000)^77).trans
    (pow_le_pow_left₀ (by norm_num) hh _)

private theorem geometric_gain {z : ℝ} (hz : 0 < z) (hz' : z ≤ 2 * (9659408/10000000:ℝ))
    {k m : ℕ} (hk : k < 14000 * (m+1)) :
    z^k * (43/1000:ℝ)^m ≤ 32 * (2 * (965725/1000000:ℝ))^k := by
  let r := (9997765/10000000:ℝ)
  have hr : (43/1000:ℝ) ≤ r^14000 :=
    tilt_reserve.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by decide))
  have h₀ : (43/1000:ℝ)^m ≤ 32 * r^k := by
    calc
      _ ≤ 32 * (43/1000:ℝ)^(m+1) := by rw [pow_succ]; linarith [show (0:ℝ) ≤ (43/1000)^m by positivity]
      _ ≤ 32 * (r^14000)^(m+1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hr _) (by norm_num)
      _ ≤ _ := by
        rw [← pow_mul]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one
          (by unfold r; norm_num) (by unfold r; norm_num) hk.le) (by norm_num)
  calc
    _ ≤ z^k * (32*r^k) := mul_le_mul_of_nonneg_left h₀ (by positivity)
    _ = 32 * (z*r)^k := by rw [mul_pow, mul_left_comm]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply pow_le_pow_left₀ (by unfold r; positivity)
      unfold r
      linarith only [hz']


/-- For fixed segment positions and lengths, the second tilt already gives
a slightly stronger exponential rate than required after taking a union. -/
theorem segment_card (k m i u j v : ℕ) (hk : k < 14000 * (m+1)) (hi : i+u ≤ j) (hj : j+v ≤ k)
    (hv : u+v ≤ 2000*m) (lo : ℕ) (S : Finset ℕ) (hS : ∀ x ∈ S, lo ≤ x ∧ x < lo+2^k)
    (hg : ∀ x ∈ S, 2^k ≤ 3^oddInputs k x * 2^(6*m/5))
    (hl : ∀ x ∈ S, 2^(u+v+78*m) < 3^(oddInputs u (shortcut^[i] x) + oddInputs v (shortcut^[j] x))) :
    (S.card : ℝ) ≤ 32 * (2 * (965725/1000000:ℝ))^k := by
  let a : ℝ := 1679992177 / 1000000000
  let b : ℝ := 1387244633 / 1000000000
  let c : ℝ := 1129830964 / 1000000000
  let d : ℝ := 1080059738 / 1000000000
  have ha : 0 < a := by unfold a; norm_num
  have hb : 0 < b := by unfold b; norm_num
  have hc : 0 < c := by unfold c; norm_num
  have hd : 0 < d := by unfold d; norm_num
  have hw := tilted_card k m i u j v hi hj lo S hS hg hl ha (by unfold a; norm_num)
    hb (by unfold b; norm_num) hc (by unfold c; norm_num) hd (by unfold d; norm_num)
  have ht := segment_cost (show 0 ≤ (1+a*c)/((1+a)*d) by positivity)
    (by unfold a c d; norm_num) hd (by unfold d; norm_num) hv
  rw [mul_assoc] at hw
  exact hw.trans ((mul_le_mul_of_nonneg_left ht (by positivity)).trans
    (geometric_gain (by positivity) (by unfold a b; norm_num) hk))

end Collatz.Barrier.Strong
