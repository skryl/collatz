import Collatz.AdaptiveSchedule
import Collatz.TracePacking
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# A weighted parity count relative to the target rank

Use the exponential weight with slope 20/41. The approach to rank R
costs a factor at most 1.00000009 per bit of R and 1.0345 per bit of
the excess rank. The latter combines with the binomial decay to give a
summable geometric series. All comparisons use rational arithmetic.
-/

namespace Collatz.Adaptive

open Finset Collatz.Descent
open scoped Classical

def blocked (R q : ℕ) : Finset ℕ :=
  (Icc 1 (2^q)).filter fun v => 2^(nextRank R q) < shortcut^[q] v

private theorem weight {a b : ℝ} (ha : 0 ≤ a) (ha' : 3^20 ≤ a^41)
    (hb : 0 < b) (hb' : b^41 ≤ 2^20) {q v R : ℕ} (hv : v ∈ blocked R q) :
    b^(nextRank R q) ≤ 2 * a^(oddInputs q v) := by
  obtain ⟨hv, ht⟩ := mem_filter.mp hv
  have hc : 2 ^ nextRank R q ≤ 2 * 3 ^ oddInputs q v := by
    apply ht.le.trans
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos q)
    apply (Trace.endpoint_scaled q v).trans
    rw [show 2 ^ q * (2 * 3 ^ oddInputs q v) =
      3 ^ oddInputs q v * (2 * 2 ^ q) by ac_rfl]
    exact Nat.mul_le_mul_left _ (by have := (mem_Icc.mp hv).2; omega)
  have hr : (2 : ℝ)^nextRank R q ≤ 2 * 3 ^ oddInputs q v := by exact_mod_cast hc
  apply le_of_pow_le_pow_left₀ (by decide : 41 ≠ (0:ℕ)) (by positivity)
  calc
    _ = (b^41)^(nextRank R q) := by rw [← pow_mul, Nat.mul_comm, pow_mul]
    _ ≤ ((2:ℝ)^20)^(nextRank R q) := pow_le_pow_left₀ (by positivity) hb' _
    _ = ((2:ℝ)^nextRank R q)^20 := by rw [← pow_mul, Nat.mul_comm, pow_mul]
    _ ≤ (2 * (3:ℝ)^(oddInputs q v))^20 := pow_le_pow_left₀ (by positivity) hr _
    _ = 2^20 * ((3:ℝ)^20)^(oddInputs q v) := by
      rw [mul_pow, ← pow_mul, Nat.mul_comm, pow_mul]
    _ ≤ 2^41 * (a^41)^(oddInputs q v) :=
      mul_le_mul (by norm_num) (pow_le_pow_left₀ (by positivity) ha' _) (by positivity)
        (by positivity)
    _ = _ := by rw [mul_pow, ← pow_mul, Nat.mul_comm, pow_mul]

private theorem cost {b : ℝ} (hb : 1 ≤ b) (hub : b ≤ 1403/1000)
    {R q : ℕ} (hq : R < q) :
    b^(q-nextRank R q) ≤
      2 * (100000009/100000000:ℝ)^R * (10345/10000:ℝ)^(q-R) := by
  have h₁ : b ≤ (100000009/100000000:ℝ)^5000000 := by
    have h := one_add_mul_le_pow (show (-2:ℝ) ≤ 9/100000000 by norm_num) 5000000
    norm_num only [Nat.cast_ofNat, show (1:ℝ)+9/100000000 = 100000009/100000000 by norm_num] at h
    exact hub.trans ((by norm_num : (1403/1000:ℝ) ≤ 29/20).trans h)
  have h₂ : b ≤ (10345/10000:ℝ)^10 := hub.trans (by norm_num)
  have hu := (rank_bounds hq).2.2.2
  calc
    _ ≤ b^(1 + R/5000000 + (q-R)/10) := pow_le_pow_right₀ hb (by omega)
    _ = b * b^(R/5000000) * b^((q-R)/10) := by rw [pow_add, pow_add, pow_one]
    _ ≤ 2 * ((100000009/100000000:ℝ)^5000000)^(R/5000000) *
        ((10345/10000:ℝ)^10)^((q-R)/10) := by
      have : 0 ≤ b := by linarith
      exact mul_le_mul (mul_le_mul (by linarith only [hub])
        (pow_le_pow_left₀ this h₁ _) (by positivity) (by norm_num))
        (pow_le_pow_left₀ this h₂ _) (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← pow_mul, ← pow_mul]
      exact mul_le_mul (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num) (by omega)) (by norm_num))
        (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity) (by positivity)

/-- The exponentially small factor at the target is uniform in the
starting rank, with additional decay for each extra bit. -/
theorem blocked_card {R q : ℕ} (hq : R < q) :
    ((blocked R q).card : ℝ) ≤
      4 * 2^q * (9659067/10000000:ℝ)^R * (9993/10000:ℝ)^(q-R) := by
  let a : ℝ := 1709000051 / 1000000000
  let b : ℝ := 1402309577 / 1000000000
  have ha : 0 ≤ a := by unfold a; norm_num
  have ha' : 3^20 ≤ a^41 := by unfold a; norm_num
  have hb : 0 < b := by unfold b; norm_num
  have hb' : b^41 ≤ 2^20 := by unfold b; norm_num
  let p := nextRank R q
  have hp : p ≤ q := (rank_bounds hq).2.1.le
  have hw : ((blocked R q).card:ℝ) * b^p ≤ 2 * (1+a)^q := by
    calc
      _ = ∑ _v ∈ blocked R q, b^p := by simp
      _ ≤ ∑ v ∈ blocked R q, 2 * a^oddInputs q v :=
        sum_le_sum fun _ hv => weight ha ha' hb hb' hv
      _ = 2 * ∑ v ∈ blocked R q, a^oddInputs q v := (mul_sum _ _ _).symm
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Trace.interval_parity_sum q 1 _ _ a ha
        intro v hv
        have := mem_Icc.mp (mem_filter.mp hv).1
        omega
  let z := (1+a)/(2*b)
  have hz : 0 < z := by unfold z; positivity
  have h₀ : z * (100000009/100000000) ≤ 9659067/10000000 := by unfold z a b; norm_num
  have h₁ : z * (10345/10000) ≤ 9993/10000 := by unfold z a b; norm_num
  calc
    _ ≤ 2 * (1+a)^q / b^p := (le_div_iff₀ (by positivity)).mpr hw
    _ = 2 * 2^q * z^q * b^(q-p) := by
      unfold z
      rw [div_pow (1+a) (2*b), mul_pow, pow_sub₀ _ hb.ne' hp]
      field_simp
    _ ≤ 2 * 2^q * z^q * (2 * (100000009/100000000:ℝ)^R * (10345/10000:ℝ)^(q-R)) :=
      mul_le_mul_of_nonneg_left (cost (by unfold b; norm_num) (by unfold b; norm_num) hq)
        (by positivity)
    _ = 4 * 2^q * (z * (100000009/100000000))^R * (z * (10345/10000))^(q-R) := by
      have he : z^q = z^R * z^(q-R) := by rw [← pow_add, Nat.add_sub_of_le hq.le]
      rw [he, mul_pow, mul_pow]
      ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) h₀ _) (by positivity))
        (pow_le_pow_left₀ (by positivity) h₁ _) (by positivity) (by positivity)

end Collatz.Adaptive
