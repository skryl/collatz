import Collatz.Mean
import Collatz.PassagePower

/-!
# Choosing a parity length for the mean comparison

At scale `k`, the digit estimate uses `t = c*k` bits. Reserving
two further groups of `k` bits leaves at least `2^k` complete
periods in half the sample. The fifth power of the scale pays for
the fourth power of the binary rank and the fixed threshold cost.
-/

namespace Collatz.Mean

open Finset

/-- The quotient by a fixed positive scale is within a factor of two
of its unrounded value once the quotient is positive. -/
private theorem scale_choice (d K N : ℕ) (hd : 0 < d) (hK : 0 < K)
    (hN : 2^(d*K) ≤ N) :
    ∃ k : ℕ, K ≤ k ∧ d*k ≤ N.log2 ∧ N.log2 ≤ (2*d)*k := by
  have hp : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hl := (Nat.le_log2 hp.ne').mpr hN
  let k := N.log2 / d
  have hk : K ≤ k := (Nat.le_div_iff_mul_le hd).mpr (by rwa [Nat.mul_comm])
  refine ⟨k, hk, Nat.mul_div_le _ _, ?_⟩
  calc
    N.log2 ≤ d*(k+1) := (Nat.lt_mul_div_succ N.log2 hd).le
    _ ≤ d*(2*k) := Nat.mul_le_mul_left d (by omega)
    _ = (2*d)*k := by ac_rfl

private theorem complete_periods (c k N : ℕ) (hk : 0 < k) (h : (c+2)*k ≤ N.log2) :
    ∃ M : ℕ, 2^k ≤ M ∧ 2^(c*k)*M ≤ N/2 ∧ N/2 < 2^(c*k)*(M+1) := by
  let t := c*k
  have ht : 0 < 2^t := Nat.two_pow_pos t
  refine ⟨N/2 / 2^t, ?_, Nat.mul_div_le _ _, Nat.lt_mul_div_succ _ ht⟩
  apply (Nat.le_div_iff_mul_le ht).mpr
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
  rw [← pow_add, ← pow_succ]
  have hl : k+t+1 ≤ N.log2 := by
    rw [Nat.add_mul] at h
    unfold t
    omega
  have hp : N ≠ 0 := by
    intro he
    rw [he, Nat.log2_zero] at hl
    omega
  exact (Nat.le_log2 hp).mp hl

private theorem digit_error (t k M : ℕ) (hk : 0 < k) (hm : 2^k ≤ M)
    (E C : ℝ) (he : 1 ≤ E)
    (h : 3 / (2:ℝ)^k + (∑ j ∈ range k, Digit.total t j) + (99/100:ℝ)^k ≤ C / (k:ℝ)^5) :
    Digit.total t 0 + E / M ≤ E*C / (k:ℝ)^5 := by
  have hu : 1 / (M:ℝ) ≤ 3 / (2:ℝ)^k := by
    calc
      _ ≤ 1 / (2:ℝ)^k :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast hm)
      _ ≤ _ := div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have ht : Digit.total t 0 ≤ ∑ j ∈ range k, Digit.total t j :=
    single_le_sum (fun j _ => Digit.total_nonneg t j) (mem_range.mpr hk)
  have hb : 1 / (M:ℝ) + Digit.total t 0 ≤ C / (k:ℝ)^5 :=
    (add_le_add hu ht).trans ((le_add_of_nonneg_right (by positivity)).trans h)
  calc
    _ ≤ E * Digit.total t 0 + E / M :=
      add_le_add_left (le_mul_of_one_le_left (Digit.total_nonneg _ _) he) _
    _ = E * (1 / (M:ℝ) + Digit.total t 0) := by rw [mul_add, mul_one_div, add_comm]
    _ ≤ _ := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hb (by linarith)

private theorem fifth_to_fourth (A L x k : ℝ) (ha : 0 ≤ A) (hx : 0 < x) (hk : 0 < k)
    (hscale : x ≤ L*k) (hlarge : A*L^4 ≤ k) :
    A / k^5 ≤ 1 / x^4 := by
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  calc
    _ ≤ A * (L*k)^4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hscale 4) ha
    _ = A*L^4*k^4 := by rw [mul_pow, mul_assoc]
    _ ≤ k*k^4 := mul_le_mul_of_nonneg_right hlarge (by positivity)
    _ = k^5 := (pow_succ' k 4).symm

/-- Choose the number of steps and the number of complete periods
so that all digit and boundary errors fit a fourth power of the rank. -/
theorem schedule (B : ℕ) : ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ t M : ℕ,
    0 < M ∧ 2^t*M ≤ N/2 ∧ N/2 < 2^t*(M+1) ∧
    Digit.total t 0 + (3*(B:ℝ)+10)/M ≤ 1 / (N.log2:ℝ)^4 := by
  obtain ⟨C, hc, k₀, hC⟩ := Passage.power_error 5
  let c : ℕ := 100^(10*6)
  let d := c+2
  let E : ℝ := 3*(B:ℝ)+10
  have he : 1 ≤ E := by unfold E; linarith [Nat.cast_nonneg (α := ℝ) B]
  have hd : 0 < d := Nat.succ_pos _
  obtain ⟨K, hK⟩ := exists_nat_ge (E*C*((2*d : ℕ):ℝ)^4)
  refine ⟨2^(d*(max K k₀+1)), ?_⟩
  intro N hN
  obtain ⟨k, hk, hlo, hhi⟩ := scale_choice d _ N hd (Nat.succ_pos _) hN
  have hkpos : 0 < k := lt_of_lt_of_le (Nat.succ_pos _) hk
  have hmax := (Nat.le_succ _).trans hk
  obtain ⟨M, hm, hleft, hright⟩ := complete_periods c k N hkpos hlo
  refine ⟨c*k, M, (Nat.two_pow_pos k).trans_le hm, hleft, hright, ?_⟩
  apply (digit_error (c*k) k M hkpos hm E C he (hC k (le_max_right _ _ |>.trans hmax))).trans
  have hr : 0 < N.log2 := (Nat.mul_pos hd hkpos).trans_le hlo
  apply fifth_to_fourth (E*C) ((2*d : ℕ):ℝ) _ _ (mul_nonneg (by linarith only [he]) hc)
    (Nat.cast_pos.mpr hr) (Nat.cast_pos.mpr hkpos) (by exact_mod_cast hhi)
  exact hK.trans (Nat.cast_le.mpr ((le_max_left _ _).trans hmax))

end Collatz.Mean
