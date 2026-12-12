import Collatz.DigitIteration
import Collatz.Passage

/-!
# Power savings for a complete progression comparison

The digit estimate uses ten iterations per requested power, plus ten
to pay for summing the tested digits. The geometric errors satisfy
the same power bound with an explicit constant.
-/

namespace Collatz.Passage

open Finset

private theorem tenth_scale (k : ℕ) (hk : 3^10 ≤ k) :
    ∃ L : ℕ, 3 ≤ L ∧ L^10 ≤ k ∧ k ≤ (2*L)^10 := by
  have h : ∃ l : ℕ, k < (l+1)^10 :=
    ⟨k, lt_of_lt_of_le (Nat.lt_succ_self k)
      (le_self_pow₀ (Nat.succ_pos k) (by decide : 10 ≠ 0))⟩
  let L := Nat.find h
  have hu : k < (L+1)^10 := Nat.find_spec h
  have hl : 3 ≤ L := by
    by_contra! h'
    exact hu.not_ge ((Nat.pow_le_pow_left h' 10).trans hk)
  refine ⟨L, hl, ?_, hu.le.trans (Nat.pow_le_pow_left (by omega) 10)⟩
  have ht : ¬ k < (L-1+1)^10 := Nat.find_min h (show L-1 < L by omega)
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ L), not_lt] at ht

private theorem linear_tail (m : ℕ) : (m+1 : ℝ) * (99/100 : ℝ)^m ≤ 100 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have h : (99/100 : ℝ)^m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [Nat.cast_succ, pow_succ]
    linarith only [h, ih]

private theorem geometric_power (k a : ℕ) :
    (k : ℝ)^a * (99/100 : ℝ)^k ≤ (100 * (a+1 : ℝ))^a := by
  let m := k/(a+1)
  have hm : m*a ≤ k := (Nat.mul_le_mul_left m (Nat.le_succ a)).trans
    (Nat.div_mul_le_self k (a+1))
  have hk : k ≤ (m+1)*(a+1) :=
    ((Nat.div_lt_iff_lt_mul (Nat.succ_pos a)).mp (Nat.lt_succ_self m)).le
  have hk' : (k:ℝ) ≤ (m+1 : ℝ)*(a+1) := by exact_mod_cast hk
  calc
    _ ≤ (k : ℝ)^a * (99/100 : ℝ)^(m*a) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm) (by positivity)
    _ = ((k : ℝ) * (99/100 : ℝ)^m)^a := by rw [pow_mul, mul_pow]
    _ ≤ _ := by
      apply pow_le_pow_left₀ (by positivity)
      apply (mul_le_mul_of_nonneg_right hk' (by positivity : 0 ≤ (99/100 : ℝ)^m)).trans
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right (linear_tail m) (by positivity)

private theorem digit_power (k a : ℕ) (hk : 3^10 ≤ k) :
    (k : ℝ)^a * (∑ j ∈ range k, Digit.total (100^(10*(a+1))*k) j) ≤
      (9600 : ℝ)^(10*(a+1)) := by
  obtain ⟨L, hL, hlo, hhi⟩ := tenth_scale k hk
  have hp : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  have hu : (k : ℝ) ≤ (2 * (L : ℝ))^10 := by exact_mod_cast hhi
  have hs : (∑ j ∈ range k, Digit.total (100^(10*(a+1))*k) j) ≤
      (k : ℝ) * (4800/(L : ℝ))^(10*(a+1)) := by
    refine (sum_le_sum fun j hj =>
      Digit.total_power _ k j (10*(a+1)) L hL hlo (mem_range.mp hj) le_rfl).trans_eq ?_
    rw [sum_const, card_range, nsmul_eq_mul]
  calc
    _ ≤ (k : ℝ)^a * (k * (4800/(L : ℝ))^(10*(a+1))) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = (k : ℝ)^(a+1) * (4800/(L : ℝ))^(10*(a+1)) := by rw [pow_succ, mul_assoc]
    _ ≤ ((2 * (L : ℝ))^10)^(a+1) * (4800/(L : ℝ))^(10*(a+1)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hu _) (by positivity)
    _ = _ := by
      rw [← pow_mul, ← mul_pow, mul_assoc, mul_div_cancel₀ _ hp.ne']
      norm_num

/-- All three errors admit the requested power for every k ≥ 3^10. -/
theorem power_error (a : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀,
    3 / (2:ℝ)^k + (∑ j ∈ range k, Digit.total (100^(10*(a+1))*k) j) +
      (99/100:ℝ)^k ≤ C / (k:ℝ)^a := by
  refine ⟨4 * (100 * (a+1 : ℝ))^a + (9600 : ℝ)^(10*(a+1)), by positivity, 3^10, ?_⟩
  intro k hk
  have hp : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have h : 3 / (2:ℝ)^k ≤ 3 * (99/100 : ℝ)^k := by
    rw [div_eq_mul_inv, ← inv_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) k) (by norm_num)
  apply (le_div_iff₀ (pow_pos hp a)).mpr
  have hb := mul_le_mul_of_nonneg_left h (pow_pos hp a).le
  linarith only [hb, digit_power k a hk, geometric_power k a]

end Collatz.Passage
