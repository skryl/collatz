import Collatz.SixClock
import Collatz.PacedRows

/-!
# Shorter schedules using six trits

The fast and tight rows charge extra rank drops separately. A price of
one bit per w ranks allows a lower clock coefficient.
-/

namespace Collatz.Barrier.Strong.Factor.Six
open Finset Plan.Paced
open scoped Classical

private theorem fast_gain : (9639028/10000000:ℝ) * (2:ℝ)^(5304/100000:ℝ) < 1 :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) Fast.paced_gain

private theorem tight_gain : (9637219/10000000:ℝ) * (2:ℝ)^(5331/100000:ℝ) < 1 :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) Tight.paced_gain

set_option exponentiation.threshold 512 in
set_option maxHeartbeats 1600000 in
theorem earlier_clocks (C : ℕ) (a : ℝ)
    (pair : (C,a) ∈ ([(33,51131/1000000),(35,51508/1000000),(38,51829/1000000),(40,52128/1000000),
      (44,52403/1000000),(48,52670/1000000),(50,52744/1000000),(53,52828/1000000),
      (56,52970/1000000),(64,53100/1000000),(72,53181/1000000),(88,53268/1000000),
      (112,53306/1000000)] : List (ℕ × ℝ))) :
    ∃ K : ℝ, 0 < K ∧ ∀ B > 0, ∀ X : ℕ,
      (stalled C B X).card * (B:ℝ)^a ≤ K * X := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at pair
  rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩
  · exact six_row Fast.flexible (by norm_num) (by norm_num) fast_gain 524 46 10 13 45 28 33 _ (by decide)
      (by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega)
      (by intros; norm_num; omega) (by norm_num) (by decide) (by norm_num)
  · exact six_row Fast.flexible (by norm_num) (by norm_num) fast_gain 653 38 13 17 34 27 35 _ (by decide)
      (by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega)
      (by intros; norm_num; omega) (by norm_num) (by decide) (by norm_num)
  · exact six_row Fast.flexible (by norm_num) (by norm_num) fast_gain 826 37 15 19 28 28 38 _ (by decide)
      (by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega)
      (by intros; norm_num; omega) (by norm_num) (by decide) (by norm_num)
  · exact six_row Fast.flexible (by norm_num) (by norm_num) fast_gain 1097 31 19 24 24 25 40 _ (by decide)
      (by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega)
      (by intros; norm_num; omega) (by norm_num) (by decide) (by norm_num)
  · exact six_row Fast.flexible (by norm_num) (by norm_num) fast_gain 1571 28 23 29 21 24 44 _ (by decide)
      (by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega)
      (by intros; norm_num; omega) (by norm_num) (by decide) (by norm_num)
  · exact six_row Fast.flexible (by norm_num) (by norm_num) fast_gain 2707 26 28 35 19 23 48 _ (by decide)
      (by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega)
      (by intros; norm_num; omega) (by norm_num) (by decide) (by norm_num)
  · exact six_row Fast.flexible (by norm_num) (by norm_num) fast_gain 3384 25 30 38 18 22 50 _ (by decide)
      (by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega)
      (by intros; norm_num; omega) (by norm_num) (by decide) (by norm_num)
  · exact six_row Fast.flexible (by norm_num) (by norm_num) fast_gain 4721 25 32 40 17 23 53 _ (by decide)
      (by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega)
      (by intros; norm_num; omega) (by norm_num) (by decide) (by norm_num)
  · exact six_row Fast.flexible (by norm_num) (by norm_num) fast_gain 14300 24 37 46 17 21 56 _ (by decide)
      (by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega)
      (by intros; norm_num; omega) (by norm_num) (by decide) (by norm_num)
  · exact six_row Tight.flexible (by norm_num) (by norm_num) tight_gain 4777 25 43 53 16 22 64 _ (by decide)
      (by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega)
      (by intros; norm_num; omega) (by norm_num) (by decide) (by norm_num)
  · exact six_row Tight.flexible (by norm_num) (by norm_num) tight_gain 7758 24 50 62 15 22 72 _ (by decide)
      (by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega)
      (by intros; norm_num; omega) (by norm_num) (by decide) (by norm_num)
  · exact six_row Tight.flexible (by norm_num) (by norm_num) tight_gain 24284 25 64 79 15 22 88 _ (by decide)
      (by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega)
      (by intros; norm_num; omega) (by norm_num) (by decide) (by norm_num)
  · exact six_row Tight.flexible (by norm_num) (by norm_num) tight_gain 250000 26 84 103 15 22 112 _ (by decide)
      (by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega)
      (by intros; norm_num; omega) (by norm_num) (by decide) (by norm_num)

end Collatz.Barrier.Strong.Factor.Six
