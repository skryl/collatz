import Collatz.Passage
import Collatz.TracePacking

/-!
# Contraction outside a small set of parity words

A block with at most three odd inputs per five steps loses at least
one bit of slope per 32 steps. Bound the remaining words on a full
binary period by weighting each odd input by 6/5.
-/

namespace Collatz.Passage

open Finset

theorem slope (k g : ℕ) (hg : 5*g ≤ 3*k) :
    2^(k/32) * 3^g ≤ 2^k := by
  apply (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 160 ≠ 0)).mp
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
  calc
    _ ≤ 2^(5*k) * 3^(96*k) :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
        (Nat.pow_le_pow_right (by decide) (by omega))
    _ ≤ 2^(5*k) * 2^(155*k) := by
      rw [pow_mul 3, pow_mul 2 155]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 3^96 ≤ 2^155) k)
    _ = _ := by rw [← pow_add, show 5*k + 155*k = k*160 by omega]

theorem slope_tail (k : ℕ) :
    ((((range (2^k)).filter (fun u => 3*k < 5*oddInputs k u)).card : ℝ) / 2^k) ≤
      (99 / 100 : ℝ)^k := by
  let T := (range (2^k)).filter fun u => 3*k < 5*oddInputs k u
  let a : ℝ := 6/5
  let b : ℝ := 10/9
  have ha : 1 ≤ a := by unfold a; norm_num
  have hb : 0 < b := by unfold b; norm_num
  have hc : b^5 ≤ a^3 := by unfold a b; norm_num
  have hw (u : ℕ) (hu : u ∈ T) : b^k ≤ a^oddInputs k u := by
    have hh := (mem_filter.mp hu).2
    apply le_of_pow_le_pow_left₀ (by decide : 5 ≠ (0 : ℕ)) (by positivity)
    rw [← pow_mul, Nat.mul_comm k, pow_mul, ← pow_mul a]
    exact (pow_le_pow_left₀ (by positivity) hc k).trans
      (by rw [← pow_mul]; exact pow_le_pow_right₀ ha (by omega))
  have hs : (T.card : ℝ) * b^k ≤ (1+a)^k := by
    calc
      _ = ∑ _u ∈ T, b^k := by simp
      _ ≤ ∑ u ∈ T, a^oddInputs k u := sum_le_sum hw
      _ ≤ _ := Trace.interval_parity_sum k 0 T
        (fun _ hu => ⟨Nat.zero_le _, by simpa using mem_range.mp (mem_filter.mp hu).1⟩) a
        (zero_le_one.trans ha)
  apply (div_le_iff₀ (by positivity : (0:ℝ) < 2^k)).mpr
  apply (mul_le_mul_iff_left₀ (pow_pos hb k)).mp
  rw [← mul_pow, ← mul_pow, show (99/100:ℝ) * 2 * b = 1+a by unfold a b; norm_num]
  exact hs

/-- Keep an arbitrary upper bound on the contracting words and pay
at most the exceptional fraction on all other words. -/
theorem avg_upper (k : ℕ) (f : ℕ → ℝ) (hf : ∀ n, f n ∈ Set.Icc (0:ℝ) 1)
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ u < 2^k, 5*oddInputs k u ≤ 3*k → f u ≤ B) :
    avg (2^k) f ≤ B + (99/100 : ℝ)^k := by
  have hpoint (u : ℕ) (hu : u ∈ range (2^k)) :
      f u ≤ B + if 3*k < 5*oddInputs k u then 1 else 0 := by
    split
    · exact (hf u).2.trans (le_add_of_nonneg_left hB)
    · rw [add_zero]
      exact h u (mem_range.mp hu) (by omega)
  rw [avg, Nat.cast_pow, Nat.cast_ofNat]
  refine (div_le_div_of_nonneg_right (sum_le_sum hpoint) (by positivity : (0:ℝ) ≤ 2^k)).trans ?_
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, card_range,
    nsmul_eq_mul, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat,
    add_div, mul_div_cancel_left₀ _ (by positivity : (2:ℝ)^k ≠ 0)]
  exact add_le_add le_rfl (slope_tail k)

end Collatz.Passage
