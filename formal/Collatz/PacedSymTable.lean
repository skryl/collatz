import Collatz.PacedSym
import Collatz.PacedRows

/-!
# Trading a small amount of exponent for an earlier deadline

For each calibrated schedule with extra rank allowance `R / w`,
the power of the target drops by at most `1 / w`. The original
clock corresponds to `w = 0` using division by zero in Lean.
-/

namespace Collatz.Barrier.Strong.Sym

open Finset Plan.Paced
open scoped Classical

private theorem gain : (964898/1000000:ℝ) * (2:ℝ)^(1031/20000:ℝ) < 1 :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) paced_gain

set_option exponentiation.threshold 512 in
set_option maxHeartbeats 1500000 in
/-- Earlier ordinary deadlines at successively smaller certified exponents.
The first coordinate is the shortcut coefficient, multiplied by 137/84
in the ordinary bound. -/
theorem earlier_clocks (h : UniformRate) (C : ℕ) (a : ℝ)
    (pair : (C,a) ∈ ([(33,50531/1000000),(34,50623/1000000),(35,50712/1000000),(36,50787/1000000),
      (37,50862/1000000),(38,50923/1000000),(39,50998/1000000),(40,51043/1000000),
      (41,51104/1000000),(42,51153/1000000),(43,51203/1000000),(44,51235/1000000),
      (45,51281/1000000),(46,51307/1000000),(47,51359/1000000),(48,51393/1000000),
      (49,51415/1000000),(50,51432/1000000),(51,51469/1000000),(52,51494/1000000),
      (53,51511/1000000),(54,51521/1000000)] : List (ℕ × ℝ))) :
    ∃ K : ℝ, 0 < K ∧ ∀ B > 0, ∀ X : ℕ,
      (stalled C B X).card * (B:ℝ)^a ≤ K * X := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at pair
  rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact calibrated_row (flexible_of_uniform h) (by norm_num) (by norm_num) gain 982 49 14 17 102 25 33 _ (by decide)
      (by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega)
      (by intros; norm_num [Plan.Paced.Mode.extra]; omega) (by norm_num) (by decide) (by norm_num)
  · exact calibrated_row (flexible_of_uniform h) (by norm_num) (by norm_num) gain 1079 52 14 17 86 26 34 _ (by decide)
      (by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega)
      (by intros; norm_num [Plan.Paced.Mode.extra]; omega) (by norm_num) (by decide) (by norm_num)
  · exact calibrated_row (flexible_of_uniform h) (by norm_num) (by norm_num) gain 1194 41 17 21 74 23 35 _ (by decide)
      (by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega)
      (by intros; norm_num [Plan.Paced.Mode.extra]; omega) (by norm_num) (by decide) (by norm_num)
  · exact calibrated_row (flexible_of_uniform h) (by norm_num) (by norm_num) gain 1311 44 17 21 67 24 36 _ (by decide)
      (by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega)
      (by intros; norm_num [Plan.Paced.Mode.extra]; omega) (by norm_num) (by decide) (by norm_num)
  · exact calibrated_row (flexible_of_uniform h) (by norm_num) (by norm_num) gain 1454 44 18 22 61 24 37 _ (by decide)
      (by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega)
      (by intros; norm_num [Plan.Paced.Mode.extra]; omega) (by norm_num) (by decide) (by norm_num)
  · exact calibrated_row (flexible_of_uniform h) (by norm_num) (by norm_num) gain 1595 46 18 22 56 25 38 _ (by decide)
      (by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega)
      (by intros; norm_num [Plan.Paced.Mode.extra]; omega) (by norm_num) (by decide) (by norm_num)
  · exact calibrated_row (flexible_of_uniform h) (by norm_num) (by norm_num) gain 1812 38 21 26 52 22 39 _ (by decide)
      (by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega)
      (by intros; norm_num [Plan.Paced.Mode.extra]; omega) (by norm_num) (by decide) (by norm_num)
  · exact calibrated_row (flexible_of_uniform h) (by norm_num) (by norm_num) gain 1973 41 21 26 50 23 40 _ (by decide)
      (by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega)
      (by intros; norm_num [Plan.Paced.Mode.extra]; omega) (by norm_num) (by decide) (by norm_num)
  · exact calibrated_row (flexible_of_uniform h) (by norm_num) (by norm_num) gain 2243 40 22 27 47 23 41 _ (by decide)
      (by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega)
      (by intros; norm_num [Plan.Paced.Mode.extra]; omega) (by norm_num) (by decide) (by norm_num)
  · exact calibrated_row (flexible_of_uniform h) (by norm_num) (by norm_num) gain 2519 43 22 27 45 24 42 _ (by decide)
      (by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega)
      (by intros; norm_num [Plan.Paced.Mode.extra]; omega) (by norm_num) (by decide) (by norm_num)
  · exact calibrated_row (flexible_of_uniform h) (by norm_num) (by norm_num) gain 2882 36 25 31 43 21 43 _ (by decide)
      (by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega)
      (by intros; norm_num [Plan.Paced.Mode.extra]; omega) (by norm_num) (by decide) (by norm_num)
  · exact calibrated_row (flexible_of_uniform h) (by norm_num) (by norm_num) gain 3175 38 25 31 41 22 44 _ (by decide)
      (by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega)
      (by intros; norm_num [Plan.Paced.Mode.extra]; omega) (by norm_num) (by decide) (by norm_num)
  · exact calibrated_row (flexible_of_uniform h) (by norm_num) (by norm_num) gain 3718 38 26 32 40 22 45 _ (by decide)
      (by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega)
      (by intros; norm_num [Plan.Paced.Mode.extra]; omega) (by norm_num) (by decide) (by norm_num)
  · exact calibrated_row (flexible_of_uniform h) (by norm_num) (by norm_num) gain 4116 34 28 35 39 20 46 _ (by decide)
      (by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega)
      (by intros; norm_num [Plan.Paced.Mode.extra]; omega) (by norm_num) (by decide) (by norm_num)
  · exact calibrated_row (flexible_of_uniform h) (by norm_num) (by norm_num) gain 5236 35 29 36 38 20 47 _ (by decide)
      (by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega)
      (by intros; norm_num [Plan.Paced.Mode.extra]; omega) (by norm_num) (by decide) (by norm_num)
  · exact calibrated_row (flexible_of_uniform h) (by norm_num) (by norm_num) gain 6370 35 30 37 37 20 48 _ (by decide)
      (by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega)
      (by intros; norm_num [Plan.Paced.Mode.extra]; omega) (by norm_num) (by decide) (by norm_num)
  · exact calibrated_row (flexible_of_uniform h) (by norm_num) (by norm_num) gain 7408 37 30 37 36 21 49 _ (by decide)
      (by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega)
      (by intros; norm_num [Plan.Paced.Mode.extra]; omega) (by norm_num) (by decide) (by norm_num)
  · exact calibrated_row (flexible_of_uniform h) (by norm_num) (by norm_num) gain 8475 32 33 41 36 18 50 _ (by decide)
      (by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega)
      (by intros; norm_num [Plan.Paced.Mode.extra]; omega) (by norm_num) (by decide) (by norm_num)
  · exact calibrated_row (flexible_of_uniform h) (by norm_num) (by norm_num) gain 12346 34 33 41 35 20 51 _ (by decide)
      (by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega)
      (by intros; norm_num [Plan.Paced.Mode.extra]; omega) (by norm_num) (by decide) (by norm_num)
  · exact calibrated_row (flexible_of_uniform h) (by norm_num) (by norm_num) gain 17858 34 34 42 34 20 52 _ (by decide)
      (by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega)
      (by intros; norm_num [Plan.Paced.Mode.extra]; omega) (by norm_num) (by decide) (by norm_num)
  · exact calibrated_row (flexible_of_uniform h) (by norm_num) (by norm_num) gain 25642 36 34 42 34 21 53 _ (by decide)
      (by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega)
      (by intros; norm_num [Plan.Paced.Mode.extra]; omega) (by norm_num) (by decide) (by norm_num)
  · exact calibrated_row (flexible_of_uniform h) (by norm_num) (by norm_num) gain 34483 32 36 45 33 18 54 _ (by decide)
      (by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega)
      (by intros; norm_num [Plan.Paced.Mode.extra]; omega) (by norm_num) (by decide) (by norm_num)

end Collatz.Barrier.Strong.Sym
