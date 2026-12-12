import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Absorbing the cost of the block choices
-/

namespace Collatz.Barrier

open Finset Function
open scoped Classical

/-- A fixed polynomial cost is harmless when moving to a larger geometric base. -/
theorem absorb (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (d : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ k : ℕ, ((k : ℝ)+1)^d * a^k ≤ K * b^k := by
  have hb := ha.trans_lt hab
  have ht := tendsto_pow_const_mul_const_pow_of_lt_one d
    (div_nonneg ha hb.le) ((div_lt_one hb).2 hab)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (ht.eventually (gt_mem_nhds zero_lt_one))
  refine ⟨((N:ℝ)+2)^d, by positivity, fun k => ?_⟩
  by_cases h : N+1 ≤ k
  · have hk : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have he : (k:ℝ)^d * (a/b)^k < 1 := hN k (by omega)
    rw [div_pow, ← mul_div_assoc] at he
    have he' := (div_lt_one (by positivity : (0:ℝ) < b^k)).mp he
    calc
      _ ≤ (2*(k:ℝ))^d * a^k :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)
      _ = 2^d * ((k:ℝ)^d * a^k) := by rw [mul_pow, mul_assoc]
      _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (by norm_num) (by simp) _) he'.le
        (by positivity) (by positivity)
  · have he : (k:ℝ) ≤ N := by exact_mod_cast (show k ≤ N by omega)
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) _)
      (pow_le_pow_left₀ ha hab.le _) (by positivity) (by positivity)

end Collatz.Barrier
