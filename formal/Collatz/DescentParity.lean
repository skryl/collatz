import Collatz.Descent
import Collatz.TracePacking

/-!
# A one-stage parity bound for descent

A stage of rank q has one complete parity period of possible starts.
If the endpoint stays above the lower rank, its weight in the product
measure on parity words must be large. Rational comparisons of powers
suffice, including the rounding in the lower rank.
-/

namespace Collatz.Descent

open Finset

/-- Clearing the denominator in the rank exponent costs at most one
extra factor of two in the squared weight. -/
private theorem rank_weight {b : ℝ} (hb : 0 < b) (hb' : b ^ 256 ≤ 2 ^ 127)
    (q : ℕ) : (b ^ q) ^ 2 ≤ 2 ^ (lowerRank q + 1) := by
  apply le_of_pow_le_pow_left₀ (by decide : 128 ≠ (0 : ℕ)) (by positivity)
  calc
    ((b ^ q) ^ 2) ^ 128 = (b ^ 256) ^ q := by
      rw [← pow_mul, ← pow_mul, ← pow_mul, show q * (2 * 128) = 256 * q by omega]
    _ ≤ ((2 : ℝ) ^ 127) ^ q := pow_le_pow_left₀ (by positivity) hb' q
    _ ≤ (2 ^ (lowerRank q + 1)) ^ 128 := by
      rw [← pow_mul, ← pow_mul]
      apply pow_le_pow_right₀ (by norm_num)
      unfold lowerRank
      omega

/-- A start in the bad set has sufficiently many odd departures to
pay the full rank weight. -/
private theorem bad_weight {a b : ℝ} (ha : 0 ≤ a) (ha' : 3 ≤ a ^ 2)
    (hb : 0 < b) (hb' : b ^ 256 ≤ 2 ^ 127) {q v : ℕ} (hv : v ∈ badRank q) :
    b ^ q ≤ 2 * a ^ oddInputs q v := by
  obtain ⟨hv, ht⟩ := mem_filter.mp hv
  have hc : 2 ^ lowerRank q ≤ 2 * 3 ^ oddInputs q v := by
    apply ht.le.trans
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos q)
    apply (Trace.endpoint_scaled q v).trans
    rw [show 2 ^ q * (2 * 3 ^ oddInputs q v) =
      3 ^ oddInputs q v * (2 * 2 ^ q) by ac_rfl]
    exact Nat.mul_le_mul_left _ (by have := (mem_Icc.mp hv).2; omega)
  have hr : (2 : ℝ) ^ lowerRank q ≤ 2 * 3 ^ oddInputs q v := by exact_mod_cast hc
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  apply (rank_weight hb hb' q).trans
  rw [pow_succ', mul_pow, ← pow_mul a, Nat.mul_comm (oddInputs q v) 2, pow_mul a, pow_two]
  rw [mul_assoc (2 : ℝ) 2]
  exact mul_le_mul_of_nonneg_left (hr.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) ha' _) (by norm_num))) (by norm_num)

/-- The bound counts all bad starts in [1, 2^q], including the upper
endpoint of the parity period. -/
theorem badRank_card (q : ℕ) :
    ((badRank q).card : ℝ) ≤ 2 * 2 ^ q * (969 / 1000 : ℝ) ^ q := by
  let a : ℝ := 97 / 56
  let b : ℝ := 141 / 100
  have ha : 0 ≤ a := by unfold a; norm_num
  have ha' : 3 ≤ a ^ 2 := by unfold a; norm_num
  have hb : 0 < b := by unfold b; norm_num
  have hb' : b ^ 256 ≤ 2 ^ 127 := by unfold b; norm_num
  have hc : (1 + a) / b ≤ 2 * (969 / 1000 : ℝ) := by unfold a b; norm_num
  have hs : (∑ v ∈ badRank q, a ^ oddInputs q v) ≤ (1 + a) ^ q := by
    apply Trace.interval_parity_sum q 1 _ _ a ha
    intro v hv
    have := mem_Icc.mp (mem_filter.mp hv).1
    omega
  have hm : ((badRank q).card : ℝ) * b ^ q ≤ 2 * (1 + a) ^ q := by
    calc
      _ = ∑ _v ∈ badRank q, b ^ q := by simp
      _ ≤ ∑ v ∈ badRank q, 2 * a ^ oddInputs q v :=
        sum_le_sum fun _ hv => bad_weight ha ha' hb hb' hv
      _ = 2 * ∑ v ∈ badRank q, a ^ oddInputs q v := (mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (by norm_num)
  rw [mul_assoc, ← mul_pow]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hc q) (by norm_num))
  rw [div_pow, ← mul_div_assoc]
  exact (le_div_iff₀ (by positivity)).mpr hm

end Collatz.Descent
