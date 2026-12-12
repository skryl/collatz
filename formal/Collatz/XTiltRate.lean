import Collatz.StrongTilt

/-!
# Cost of disjoint segments of high combined growth

The full-word tilt uses the slope 20/43 in the atypical estimate.
An additional tilt of slope 7/41 on two disjoint segments of length at most
`1000 * m` each pays for both the initial tolerance and a geometric gain.
All numerical comparisons are rational.
-/

namespace Collatz.Barrier.Strong.X

open Finset

/-- The extra global tolerance `G` costs no more than the factor `2^G`. -/
private theorem deficit_price {a b F : ℝ}
    (ha : 0 < a) (ha' : 3^20 ≤ a^43) (hb : 0 < b) (hb' : b^43 ≤ 2^20)
    (hf : 0 < F) (hf' : 2^44 ≤ F^43) {k m G t : ℕ}
    (h : 2^k ≤ 3^t * 2^(11*m/5+G)) :
    b^k ≤ (2^G * F^m) * a^t := by
  have hr : (2:ℝ)^k ≤ 3^t * 2^(11*m/5+G) := by exact_mod_cast h
  apply le_of_pow_le_pow_left₀ (by decide : 43 ≠ (0:ℕ)) (by positivity)
  calc
    _ = (b^43)^k := by rw [pow_right_comm]
    _ ≤ ((2:ℝ)^20)^k := pow_le_pow_left₀ (by positivity) hb' _
    _ = ((2:ℝ)^k)^20 := by rw [pow_right_comm]
    _ ≤ (3^t * (2:ℝ)^(11*m/5+G))^20 := pow_le_pow_left₀ (by positivity) hr _
    _ = (2:ℝ)^((11*m/5+G)*20) * (3^20)^t := by
      rw [mul_pow, ← pow_mul (2:ℝ), pow_right_comm (3:ℝ), mul_comm]
    _ ≤ (2:ℝ)^(G*43+44*m) * (a^43)^t := by
      apply mul_le_mul _ (pow_le_pow_left₀ (by norm_num) ha' _) (by positivity) (by positivity)
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    _ ≤ ((2:ℝ)^G)^43 * (F^43)^m * (a^43)^t := by
      rw [pow_add, pow_mul, pow_mul (2:ℝ) 44]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hf' _) (by positivity))
        (by positivity)
    _ = _ := by rw [mul_pow, mul_pow, pow_right_comm F, pow_right_comm a]

private theorem local_price {c d : ℝ} (hc : 0 < c) (hc' : 3^7 ≤ c^41)
    (hd : 0 < d) (hd' : d^41 ≤ 2^7) {v m t : ℕ}
    (h : 2^(v+116*m) < 3^t) :
    d^(v+116*m) ≤ c^t := by
  have hr : (2:ℝ)^(v+116*m) ≤ 3^t := by exact_mod_cast h.le
  apply le_of_pow_le_pow_left₀ (by decide : 41 ≠ (0:ℕ)) (by positivity)
  calc
    _ = (d^41)^(v+116*m) := by rw [pow_right_comm]
    _ ≤ ((2:ℝ)^7)^(v+116*m) := pow_le_pow_left₀ (by positivity) hd' _
    _ = ((2:ℝ)^(v+116*m))^7 := by rw [pow_right_comm]
    _ ≤ ((3:ℝ)^t)^7 := pow_le_pow_left₀ (by positivity) hr _
    _ = ((3:ℝ)^7)^t := by rw [pow_right_comm]
    _ ≤ (c^41)^t := pow_le_pow_left₀ (by norm_num) hc' _
    _ = _ := by rw [pow_right_comm]

private theorem tilted_card (k m G i u j v : ℕ) (hi : i+u ≤ j) (hj : j+v ≤ k)
    (lo : ℕ) (S : Finset ℕ) (hS : ∀ x ∈ S, lo ≤ x ∧ x < lo+2^k)
    (hg : ∀ x ∈ S, 2^k ≤ 3^oddInputs k x * 2^(11*m/5+G))
    (hl : ∀ x ∈ S, 2^(u+v+116*m) < 3^(oddInputs u (shortcut^[i] x) + oddInputs v (shortcut^[j] x)))
    {a b c d : ℝ} (ha : 0 < a) (ha' : 3^(20) ≤ a^43) (hb : 0 < b) (hb' : b^43 ≤ 2^(20))
    (hc : 0 < c) (hc' : 3^7 ≤ c^41) (hd : 0 < d) (hd' : d^41 ≤ 2^7) :
    (S.card : ℝ) ≤ 2^G * (((1+a)/b)^k * ((1+a*c)/((1+a)*d))^(u+v) * ((204/100)/d^116)^m) := by
  have hw : (S.card : ℝ) * (b^k * d^(u+v+116*m)) ≤
      (2^G * (204/100:ℝ)^m) * ((1+a)^k * ((1+a*c)/(1+a))^(u+v)) := by
    calc
      _ = ∑ _x ∈ S, b^k * d^(u+v+116*m) := by simp
      _ ≤ ∑ x ∈ S, (2^G * (204/100:ℝ)^m) * (a^oddInputs k x * c^(oddInputs u (shortcut^[i] x) + oddInputs v (shortcut^[j] x))) := by
        apply sum_le_sum
        intro x hx
        rw [← mul_assoc]
        exact mul_le_mul (deficit_price ha ha' hb hb'
          (by norm_num : (0:ℝ) < 204/100) (by norm_num) (hg x hx))
          (local_price hc hc' hd hd' (hl x hx)) (by positivity) (by positivity)
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (segment_weight k i u j v hi hj lo S hS a c ha.le hc.le)
          (by positivity)
  refine ((le_div_iff₀ (by positivity)).mpr hw).trans_eq ?_
  rw [div_pow (204/100:ℝ) (d^116), div_pow, div_pow, div_pow, div_pow, mul_pow, pow_add d (u+v), pow_mul d 116]
  field_simp


private theorem segment_cost {r d : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1002953 / 1000000)
    (hd : 0 < d) (hd' : 900000 ≤ d^116) {v m : ℕ} (hv : v ≤ 2000 * m) :
    r^v * ((204/100)/d^116)^m ≤ (87/100000:ℝ)^m := by
  let t := (1002953/1000000:ℝ)
  have ht : t^2000 ≤ 380 := by
    have h₁ : t^40 ≤ 1126/1000 := by unfold t; norm_num
    rw [show 2000 = 40 * 50 by decide, pow_mul]
    exact (pow_le_pow_left₀ (by unfold t; positivity) h₁ 50).trans (by norm_num)
  calc
    _ ≤ t^(2000*m) * ((204/100)/d^116)^m := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (pow_le_pow_left₀ hr hr' _).trans (pow_le_pow_right₀ (by norm_num) hv)
    _ = (t^2000 * ((204/100)/d^116))^m := by rw [pow_mul, mul_pow]
    _ ≤ _ := by
      apply pow_le_pow_left₀ (by unfold t; positivity)
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_right ht (by norm_num : (0:ℝ) ≤ 204/100)).trans
        ((by norm_num : (380:ℝ) * (204/100) ≤ (87/100000)*(900000)).trans
        (mul_le_mul_of_nonneg_left hd' (by norm_num)))

private theorem tilt_reserve : (87/100000:ℝ) ≤ (9995/10000:ℝ)^14014 := by
  have h := one_add_mul_le_pow (show (-2:ℝ) ≤ -5/10000 by norm_num) 14
  rw [show (1:ℝ) + -5/10000 = 9995/10000 by norm_num,
    show (1:ℝ) + (14:ℕ) * (-5/10000) = 993/1000 by norm_num] at h
  have hh : (9126/10000:ℝ) ≤ ((9995/10000)^14)^13 :=
    (by norm_num : (9126/10000:ℝ) ≤ (993/1000)^13).trans
      (pow_le_pow_left₀ (by norm_num) h _)
  rw [show 14014 = (14*13)*77 by decide, pow_mul, pow_mul]
  exact (by norm_num : (87/100000:ℝ) ≤ (9126/10000)^77).trans
    (pow_le_pow_left₀ (by norm_num) hh _)

private theorem geometric_gain {z : ℝ} (hz : 0 < z) (hz' : z ≤ 2 * (965979/1000000:ℝ))
    {k m : ℕ} (hk : k < 14000 * (m+1)) :
    z^k * (87/100000:ℝ)^m ≤ 2048 * (2 * (965499/1000000:ℝ))^k := by
  let r := (9995/10000:ℝ)
  have hr : (87/100000:ℝ) ≤ r^14000 :=
    tilt_reserve.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by decide))
  have h₀ : (87/100000:ℝ)^m ≤ 2048 * r^k := by
    calc
      _ ≤ 2048 * (87/100000:ℝ)^(m+1) := by rw [pow_succ]; linarith [show (0:ℝ) ≤ (87/100000)^m by positivity]
      _ ≤ 2048 * (r^14000)^(m+1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hr _) (by norm_num)
      _ ≤ _ := by
        rw [← pow_mul]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one
          (by unfold r; norm_num) (by unfold r; norm_num) hk.le) (by norm_num)
  calc
    _ ≤ z^k * (2048*r^k) := mul_le_mul_of_nonneg_left h₀ (by positivity)
    _ = 2048 * (z*r)^k := by rw [mul_pow, mul_left_comm]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply pow_le_pow_left₀ (by unfold r; positivity)
      unfold r
      linarith only [hz']


/-- For fixed segment positions and lengths, the second tilt already gives
a slightly stronger exponential rate than required after taking a union. -/
theorem segment_card (k m G i u j v : ℕ) (hk : k < 14000 * (m+1)) (hi : i+u ≤ j) (hj : j+v ≤ k)
    (hv : u+v ≤ 2000*m) (lo : ℕ) (S : Finset ℕ) (hS : ∀ x ∈ S, lo ≤ x ∧ x < lo+2^k)
    (hg : ∀ x ∈ S, 2^k ≤ 3^oddInputs k x * 2^(11*m/5+G))
    (hl : ∀ x ∈ S, 2^(u+v+116*m) < 3^(oddInputs u (shortcut^[i] x) + oddInputs v (shortcut^[j] x))) :
    (S.card : ℝ) ≤ 2^G * (2048 * (2 * (965499/1000000:ℝ))^k) := by
  let a : ℝ := 1666928081 / 1000000000
  let b : ℝ := 1380428609 / 1000000000
  let c : ℝ := 1206312218 / 1000000000
  let d : ℝ := 1125629237 / 1000000000
  have ha : 0 < a := by unfold a; norm_num
  have hb : 0 < b := by unfold b; norm_num
  have hc : 0 < c := by unfold c; norm_num
  have hd : 0 < d := by unfold d; norm_num
  have hw := tilted_card k m G i u j v hi hj lo S hS hg hl ha (by unfold a; norm_num)
    hb (by unfold b; norm_num) hc (by unfold c; norm_num) hd (by unfold d; norm_num)
  have ht := segment_cost (show 0 ≤ (1+a*c)/((1+a)*d) by positivity)
    (by unfold a c d; norm_num) hd (by unfold d; norm_num) hv
  rw [mul_assoc (((1+a)/b)^k)] at hw
  exact hw.trans (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left ht (by positivity)).trans
    (geometric_gain (by positivity) (by unfold a b; norm_num) hk)) (by positivity))

end Collatz.Barrier.Strong.X
