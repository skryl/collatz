import Collatz.PassageSchedule
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-! # Binary rank after one scheduled clock step -/

namespace Collatz.Clock

theorem alpha_pos : 0 < Real.log 3 / Real.log 2 :=
  div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))

theorem alpha_lt_two : Real.log 3 / Real.log 2 < 2 := by
  apply (div_lt_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr
  have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 3)
    (by norm_num : (3 : ℝ) < 2 ^ (2 : ℕ))
  rw [Real.log_pow] at h
  norm_num at h
  exact h

private theorem rank_brackets (n : ℕ) (hn : 0 < n) :
    (((n.log2 + 1 : ℕ) : ℝ) - 1) * Real.log 2 ≤ Real.log n ∧
    Real.log n ≤ ((n.log2 + 1 : ℕ) : ℝ) * Real.log 2 := by
  have hlo : (2 : ℝ)^n.log2 ≤ n := by exact_mod_cast Nat.log2_self_le hn.ne'
  have hhi : (n : ℝ) < 2^(n.log2 + 1) := by
    exact_mod_cast (Nat.log2_lt hn.ne').mp (Nat.lt_succ_self n.log2)
  constructor
  · simpa [Real.log_pow] using Real.log_le_log (by positivity) hlo
  · rw [← Real.log_pow]
    exact (Real.log_lt_log (by positivity) hhi).le

/-- Complete binary periods retain the logarithmic size to within two
bits, including the integer rounding errors on the two ranks. -/
theorem rank_error (N k t M w : ℕ) (hm : 1 ≤ M) (hl : 2^k*(2^t*M) ≤ N)
    (hu : N < 2^k*(2^t*(M+1))) :
    let x := N.log2 + 1
    let g := oddInputs k w
    let y := (3^g*(2^t*M)).log2 + 1
    |(y : ℝ) - ((x : ℝ) - (k : ℝ) + (Real.log 3 / Real.log 2)*(g : ℝ))| ≤ 2 := by
  dsimp only
  let g := oddInputs k w
  let r := 2^t * M
  have hr : 0 < r := Nat.mul_pos (Nat.two_pow_pos t) hm
  have hN : 0 < N := lt_of_lt_of_le (Nat.mul_pos (Nat.two_pow_pos k) hr) hl
  have hhi : N ≤ 2^k * r * 2 := by
    refine hu.le.trans ?_
    dsimp only [r]
    rw [Nat.mul_assoc, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  have hlow : (2:ℝ)^k * r ≤ N := by exact_mod_cast hl
  have hupp : (N:ℝ) ≤ 2^k * (r:ℝ) * 2 := by exact_mod_cast hhi
  have hlo' := Real.log_le_log (by positivity) hlow
  have hhi' := Real.log_le_log (by positivity) hupp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlo'
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow] at hhi'
  obtain ⟨hx0, hx1⟩ := rank_brackets N hN
  obtain ⟨hy0, hy1⟩ := rank_brackets (3^g*r) (by positivity)
  have he : Real.log ((3^g*r : ℕ) : ℝ) = (g:ℝ) * Real.log 3 + Real.log r := by
    push_cast
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  rw [he] at hy0 hy1
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  change |(((3^g*r).log2 + 1 : ℕ) : ℝ) -
    (((N.log2 + 1 : ℕ) : ℝ) - k + (Real.log 3 / Real.log 2) * g)| ≤ 2
  rw [abs_le]
  constructor <;> field_simp <;> linarith

end Collatz.Clock
