import Collatz.PacedFactor
import Collatz.PacedRows

/-!
# Trading a small amount of exponent for an earlier deadline

For each calibrated schedule with extra rank allowance `R / w`,
the power of the target drops by at most `1 / w`. The original
clock corresponds to `w = 0` using division by zero in Lean.
-/

namespace Collatz.Barrier.Strong.Factor

open Finset Plan.Paced
open scoped Classical

private theorem gain : (964589/1000000:ℝ) * (2:ℝ)^(5201/100000:ℝ) < 1 :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) paced_gain

set_option exponentiation.threshold 512 in
set_option maxHeartbeats 1500000 in
/-- Earlier ordinary deadlines at successively smaller certified exponents.
The first coordinate is the shortcut coefficient, multiplied by 137/84
in the ordinary bound. -/
theorem earlier_clocks (h : UniformRate) (C : ℕ) (a : ℝ)
    (pair : (C,a) ∈ ([(33,50690/1000000),(34,50773/1000000),(35,50932/1000000),(36,51040/1000000),
      (37,51127/1000000),(38,51198/1000000),(39,51276/1000000),(40,51392/1000000),
      (41,51430/1000000),(42,51472/1000000),(43,51533/1000000),(44,51617/1000000),
      (45,51672/1000000),(46,51706/1000000),(47,51735/1000000),(48,51778/1000000),
      (49,51827/1000000),(50,51845/1000000),(51,51879/1000000),(52,51923/1000000),
      (53,51950/1000000),(54,51965/1000000),(55,51975/1000000)] : List (ℕ × ℝ))) :
    ∃ K : ℝ, 0 < K ∧ ∀ B > 0, ∀ X : ℕ,
      (stalled C B X).card * (B:ℝ)^a ≤ K * X := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at pair
  rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact calibrated_row (flexible_of_uniform h) (by norm_num) (by norm_num) gain 758 55 11 14 76 27 33 _ (by decide)
      (by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega)
      (by intros; norm_num; omega) (by norm_num) (by decide) (by norm_num)
  · exact calibrated_row (flexible_of_uniform h) (by norm_num) (by norm_num) gain 809 58 11 14 68 29 34 _ (by decide)
      (by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega)
      (by intros; norm_num; omega) (by norm_num) (by decide) (by norm_num)
  · exact calibrated_row (flexible_of_uniform h) (by norm_num) (by norm_num) gain 928 46 14 18 56 26 35 _ (by decide)
      (by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega)
      (by intros; norm_num; omega) (by norm_num) (by decide) (by norm_num)
  · exact calibrated_row (flexible_of_uniform h) (by norm_num) (by norm_num) gain 1031 45 15 19 50 26 36 _ (by decide)
      (by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega)
      (by intros; norm_num; omega) (by norm_num) (by decide) (by norm_num)
  · exact calibrated_row (flexible_of_uniform h) (by norm_num) (by norm_num) gain 1133 44 16 20 46 26 37 _ (by decide)
      (by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega)
      (by intros; norm_num; omega) (by norm_num) (by decide) (by norm_num)
  · exact calibrated_row (flexible_of_uniform h) (by norm_num) (by norm_num) gain 1232 41 17 22 43 25 38 _ (by decide)
      (by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega)
      (by intros; norm_num; omega) (by norm_num) (by decide) (by norm_num)
  · exact calibrated_row (flexible_of_uniform h) (by norm_num) (by norm_num) gain 1363 40 18 23 40 25 39 _ (by decide)
      (by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega)
      (by intros; norm_num; omega) (by norm_num) (by decide) (by norm_num)
  · exact calibrated_row (flexible_of_uniform h) (by norm_num) (by norm_num) gain 1619 38 20 25 37 24 40 _ (by decide)
      (by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega)
      (by intros; norm_num; omega) (by norm_num) (by decide) (by norm_num)
  · exact calibrated_row (flexible_of_uniform h) (by norm_num) (by norm_num) gain 1725 40 20 25 36 25 41 _ (by decide)
      (by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega)
      (by intros; norm_num; omega) (by norm_num) (by decide) (by norm_num)
  · exact calibrated_row (flexible_of_uniform h) (by norm_num) (by norm_num) gain 1859 41 20 25 34 26 42 _ (by decide)
      (by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega)
      (by intros; norm_num; omega) (by norm_num) (by decide) (by norm_num)
  · exact calibrated_row (flexible_of_uniform h) (by norm_num) (by norm_num) gain 2097 37 22 28 33 24 43 _ (by decide)
      (by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega)
      (by intros; norm_num; omega) (by norm_num) (by decide) (by norm_num)
  · exact calibrated_row (flexible_of_uniform h) (by norm_num) (by norm_num) gain 2545 35 24 30 31 23 44 _ (by decide)
      (by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega)
      (by intros; norm_num; omega) (by norm_num) (by decide) (by norm_num)
  · exact calibrated_row (flexible_of_uniform h) (by norm_num) (by norm_num) gain 2959 35 25 31 30 23 45 _ (by decide)
      (by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega)
      (by intros; norm_num; omega) (by norm_num) (by decide) (by norm_num)
  · exact calibrated_row (flexible_of_uniform h) (by norm_num) (by norm_num) gain 3290 37 25 31 30 24 46 _ (by decide)
      (by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega)
      (by intros; norm_num; omega) (by norm_num) (by decide) (by norm_num)
  · exact calibrated_row (flexible_of_uniform h) (by norm_num) (by norm_num) gain 3637 33 27 34 29 22 47 _ (by decide)
      (by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega)
      (by intros; norm_num; omega) (by norm_num) (by decide) (by norm_num)
  · exact calibrated_row (flexible_of_uniform h) (by norm_num) (by norm_num) gain 4311 33 28 35 28 22 48 _ (by decide)
      (by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega)
      (by intros; norm_num; omega) (by norm_num) (by decide) (by norm_num)
  · exact calibrated_row (flexible_of_uniform h) (by norm_num) (by norm_num) gain 5465 34 29 36 28 23 49 _ (by decide)
      (by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega)
      (by intros; norm_num; omega) (by norm_num) (by decide) (by norm_num)
  · exact calibrated_row (flexible_of_uniform h) (by norm_num) (by norm_num) gain 6061 35 29 36 27 24 50 _ (by decide)
      (by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega)
      (by intros; norm_num; omega) (by norm_num) (by decide) (by norm_num)
  · exact calibrated_row (flexible_of_uniform h) (by norm_num) (by norm_num) gain 7634 35 30 37 27 24 51 _ (by decide)
      (by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega)
      (by intros; norm_num; omega) (by norm_num) (by decide) (by norm_num)
  · exact calibrated_row (flexible_of_uniform h) (by norm_num) (by norm_num) gain 11495 31 33 41 26 21 52 _ (by decide)
      (by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega)
      (by intros; norm_num; omega) (by norm_num) (by decide) (by norm_num)
  · exact calibrated_row (flexible_of_uniform h) (by norm_num) (by norm_num) gain 16667 31 34 42 26 21 53 _ (by decide)
      (by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega)
      (by intros; norm_num; omega) (by norm_num) (by decide) (by norm_num)
  · exact calibrated_row (flexible_of_uniform h) (by norm_num) (by norm_num) gain 22223 33 34 42 26 22 54 _ (by decide)
      (by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega)
      (by intros; norm_num; omega) (by norm_num) (by decide) (by norm_num)
  · exact calibrated_row (flexible_of_uniform h) (by norm_num) (by norm_num) gain 28572 31 35 44 25 21 55 _ (by decide)
      (by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega)
      (by intros; norm_num; omega) (by norm_num) (by decide) (by norm_num)

end Collatz.Barrier.Strong.Factor
