import Collatz.TritTransfer
import Collatz.TritFour
import Collatz.BarrierSplitPair

/-!
# A uniform ternary fourth moment at an arbitrary shift
-/

namespace Collatz.Trit

open Finset Function Barrier
open scoped Classical


/-- Meet the five-digit initialization cost with an explicit constant. -/
theorem pair_square (L m : ℕ) :
    (∑ x ∈ range (3^m), (mainMass m L L 1 x)^2) ≤ (10:ℝ)^25 * rate^m := by
  have h₀ : (243:ℝ)*((10:ℝ)^10)^2 ≤ 10^25*rate^5 := by unfold rate; norm_num
  have hr := rate_pos
  by_cases hm : 5 ≤ m
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [add_comm 5 n, show 3^(n+5) = 243*3^n by rw [add_comm, pow_add]; rfl]
    rw [sum_grid _ _ (by decide)]
    calc
      _ ≤ ∑ _i ∈ range 243, ((10:ℝ)^10)^2 * rate^n := by
        apply sum_le_sum
        intro i _
        apply (all_lifts n L L 1 i (by decide)).trans
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
          (by exact_mod_cast (W_bound 1 i).2) _) (by positivity)
      _ = 243*((10:ℝ)^10)^2 * rate^n := by
        rw [sum_const, card_range, nsmul_eq_mul, ← mul_assoc]
        norm_num
      _ ≤ 10^25 * rate^5 * rate^n := mul_le_mul_of_nonneg_right h₀ (by positivity)
      _ = _ := by rw [pow_add, mul_assoc, mul_comm (rate^5)]
  · calc
      _ ≤ ∑ _x ∈ range (3^m), (1:ℝ)^2 := by
        exact sum_le_sum fun _ _ => pow_le_pow_left₀ (mainMass_nonneg ..) (mainMass_le ..) _
      _ = (3:ℝ)^m := by simp
      _ ≤ (3:ℝ)^5 := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ 243*((10:ℝ)^10)^2 := by norm_num
      _ ≤ _ := h₀.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hr.le (by unfold rate; norm_num) (by omega)) (by positivity))

theorem energy : Strong.TritEnergy odds (10^25) := by
  intro L v j
  exact (four_le L v j).trans (mul_le_mul_of_nonneg_right (pair_square L v)
    (pow_nonneg (add_nonneg zero_le_one odds_pos.le) _))

end Collatz.Trit
