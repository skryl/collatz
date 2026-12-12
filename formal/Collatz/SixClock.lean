import Collatz.SixRate
import Collatz.PacedAdaptive

/-!
# Two deadlines with a six-trit estimate

The translated estimate enters a local schedule starting below the
target plus two ranks per 23 or 26. The earlier, coarser schedules
remain available for shorter deadlines.
-/

namespace Collatz.Barrier.Strong.Factor.Six

open Finset Plan.Paced
open scoped Classical

namespace Fast

def mainBudget : Budget where
  mode := .factor
  w := 0
  N := 23
  b := 41
  B := 51
  width := Or.inr rfl
  lift := by decide
  room := by decide
  starts := by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega
  time := by intro R hR Q hQ; norm_num; omega

noncomputable def mainCadence : Cadence (9639028/10000000) where
  c := mainBudget
  V := 16
  C := 60
  lo := by decide
  hi := by decide
  room := by decide
  nesting := by decide
  initial := by norm_num
  upper := by norm_num [Budget.price,mainBudget]
  lower := by norm_num [Budget.price,mainBudget]
  tangent := ⟨20, by decide⟩

theorem avoidance (r : ℝ) (hr : 9639028/10000000 < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ R X : ℕ,
      (((Icc 1 X).filter (Descent.Avoids R (60*(X.log2+1)))).card:ℝ) ≤
        K * X * r^R :=
  mainCadence.avoidance flexible r (by simpa [mainCadence,Budget.price,mainBudget] using hr)

theorem ordinary : ∃ K : ℝ, 0 < K ∧ ∀ B > 0, ∀ X : ℕ,
    (stalled 60 B X).card * (B:ℝ)^(5304/100000:ℝ) ≤ K * X := by
  apply mainCadence.ordinary flexible _ (by norm_num)
  rw [show mainCadence.c.w = 0 from rfl, Nat.cast_zero, div_zero, add_zero]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) paced_gain

/-- Ordinary Collatz descent at the scheduled deadline. -/
theorem descent : ∃ K : ℝ, 0 < K ∧ ∀ B > 0, ∀ X : ℕ,
    (((Icc 1 X).filter fun n => ∀ j, 84*j ≤ 8220*(X.log2+1) →
      B < collatz^[j] n).card:ℝ) * (B:ℝ)^(5304/100000:ℝ) ≤ K * X := by
  obtain ⟨K,hK,h⟩ := ordinary
  refine ⟨K,hK,fun B hB X => ?_⟩
  specialize h B hB X
  unfold stalled at h
  rwa [← Nat.mul_assoc, show (137:ℕ)*60 = 8220 by decide] at h

end Fast

namespace Tight

def mainBudget : Budget where
  mode := .tight
  w := 0
  N := 26
  b := 90
  B := 110
  width := Or.inr rfl
  lift := by decide
  room := by decide
  starts := by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega
  time := by intro R hR Q hQ; norm_num; omega

noncomputable def mainCadence : Cadence (9637219/10000000) where
  c := mainBudget
  V := 15
  C := 119
  lo := by decide
  hi := by decide
  room := by decide
  nesting := by decide
  initial := by norm_num
  upper := by norm_num [Budget.price,mainBudget]
  lower := by norm_num [Budget.price,mainBudget]
  tangent := ⟨21, by decide⟩

theorem avoidance (r : ℝ) (hr : 9637219/10000000 < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ R X : ℕ,
      (((Icc 1 X).filter (Descent.Avoids R (119*(X.log2+1)))).card:ℝ) ≤
        K * X * r^R :=
  mainCadence.avoidance flexible r (by simpa [mainCadence,Budget.price,mainBudget] using hr)

theorem ordinary : ∃ K : ℝ, 0 < K ∧ ∀ B > 0, ∀ X : ℕ,
    (stalled 119 B X).card * (B:ℝ)^(5331/100000:ℝ) ≤ K * X := by
  apply mainCadence.ordinary flexible _ (by norm_num)
  rw [show mainCadence.c.w = 0 from rfl, Nat.cast_zero, div_zero, add_zero]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) paced_gain

/-- Ordinary Collatz descent at the scheduled deadline. -/
theorem descent : ∃ K : ℝ, 0 < K ∧ ∀ B > 0, ∀ X : ℕ,
    (((Icc 1 X).filter fun n => ∀ j, 84*j ≤ 16303*(X.log2+1) →
      B < collatz^[j] n).card:ℝ) * (B:ℝ)^(5331/100000:ℝ) ≤ K * X := by
  obtain ⟨K,hK,h⟩ := ordinary
  refine ⟨K,hK,fun B hB X => ?_⟩
  specialize h B hB X
  unfold stalled at h
  rwa [← Nat.mul_assoc, show (137:ℕ)*119 = 16303 by decide] at h

end Tight

end Collatz.Barrier.Strong.Factor.Six
