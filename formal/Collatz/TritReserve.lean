import Collatz.TritPrice

/-!
# A common comparison for the exponential part of the count
-/

namespace Collatz.Trit

open Finset Function Barrier
open scoped Classical


private theorem binary :
    ((1001/1000:ℝ) * (z/2)^2)^1000 ≤ (10726/10000000:ℝ)^10 := by
  have hz := z_pos
  have h₁ : ((1001/1000:ℝ) * (z/2)^2)^100 ≤ 10726/10000000 := by
    apply le_trans (b := ((1001/1000:ℝ) * ((19318132/10000000)/2)^2)^100)
    · have := z_le
      gcongr
    · norm_num
  exact (pow_mul _ 100 10).trans_le (pow_le_pow_left₀ (by positivity) h₁ _)

theorem comparison_for {c : ℝ} {k m u f N : ℕ} {r T Q : ℝ} (hc : 0 ≤ c) (hk : k ≤ N*m)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (ht : 0 ≤ T) (hq : 0 ≤ Q)
    (hT : (1001/1000:ℝ)^u * (103026/100000:ℝ)^f ≤ (1001/1000:ℝ)^(1000*m) * T^m)
    (hQ : c * (10726/10000000:ℝ)^10 * T ≤ Q^4) (hR : Q ≤ r^N) :
    c^m * (1001/1000:ℝ)^u * (103026/100000:ℝ)^f * (z/2)^(2*(1000*m)) ≤ (r^k)^4 := by
  have hz := z_pos
  have hrm : Q^m ≤ r^k := by
    apply (pow_le_pow_left₀ hq hR m).trans
    rw [← pow_mul]
    exact pow_le_pow_of_le_one hr hr' hk
  calc
    _ ≤ c^m * ((1001/1000:ℝ)^(1000*m) * T^m) * (z/2)^(2*(1000*m)) := by
      rw [mul_assoc (c^m)]
      gcongr
    _ = (c * ((1001/1000:ℝ)*(z/2)^2)^1000 * T)^m := by
      rw [pow_mul (z/2), pow_mul (1001/1000:ℝ), pow_mul ((z/2)^2)]
      simp only [mul_pow, mul_comm, mul_left_comm]
    _ ≤ (Q^4)^m := by
      apply pow_le_pow_left₀ (by positivity)
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left binary hc) ht).trans hQ
    _ ≤ _ := by rw [pow_right_comm Q]; exact pow_le_pow_left₀ (by positivity) hrm _

theorem comparison {k m u f N : ℕ} {r T Q : ℝ} (hk : k ≤ N*m)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (ht : 0 ≤ T) (hq : 0 ≤ Q)
    (hT : (1001/1000:ℝ)^u * (103026/100000:ℝ)^f ≤ (1001/1000:ℝ)^(1000*m) * T^m)
    (hQ : 98 * (10726/10000000:ℝ)^10 * T ≤ Q^4) (hR : Q ≤ r^N) :
    98^m * (1001/1000:ℝ)^u * (103026/100000:ℝ)^f * (z/2)^(2*(1000*m)) ≤ (r^k)^4 :=
  comparison_for (by norm_num) hk hr hr' ht hq hT hQ hR

end Collatz.Trit
