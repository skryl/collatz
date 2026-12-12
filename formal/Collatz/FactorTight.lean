import Collatz.FactorRate
import Collatz.PacedFactor

/-!
# The smaller fixed slope allowance

A second budget for the same two stopping blocks replaces the fixed
part of the allowance by m/18. The resulting estimate is stronger at
the cost of additional rank drops.
-/

namespace Collatz.Barrier.Strong.Factor.Tight

open Finset Plan.Paced
open scoped Classical

private theorem affordable (m : ℕ) : Trit.Affordable (m/18) m (1121/1000) := by
  unfold Trit.Affordable
  apply le_of_pow_le_pow_left₀ (by decide : 18 ≠ (0:ℕ)) (by positivity)
  rw [← pow_mul, pow_right_comm (1121/1000:ℝ)]
  calc
    _ ≤ ((1403/1000:ℝ)^4*2)^m :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by norm_num) _

private theorem hold : (4025/10000000:ℝ) ≤ (99844730/100000000:ℝ)^5031 := by
  have h : (941197422/1000000000:ℝ) ≤ (99844730/100000000:ℝ)^39 := by norm_num
  rw [show (5031:ℕ) = 39*129 by decide, pow_mul]
  exact (by norm_num : (4025/10000000:ℝ) ≤ (941197422/1000000000:ℝ)^129).trans
    (pow_le_pow_left₀ (by norm_num) h _)

theorem priced : Y.PricedAt (fun m => m/18) 5030 27 (964407/1000000) :=
  Y.uniform_at (R := 9644069/10000000) (M := 10000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro m; omega) affordable (by norm_num) (by norm_num) (by norm_num)
    hold (by norm_num) (by norm_num) (by norm_num) (by linarith only [Trit.z_le])
    (by norm_num) (by norm_num) separate

theorem flexible : Flexible .tight (964407/1000000) := by
  obtain ⟨K,hK,h⟩ := priced
  refine ⟨K,hK,?_⟩
  intro k m G lo hk hk' hg
  apply le_trans _ (h k m G lo hk hk' hg)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro n hn
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨h₁,h₂⟩

set_option exponentiation.threshold 512 in
/-- Keep a strict margin in the local base for later applications. -/
theorem paced_gain : (964408/1000000:ℝ) * (2:ℝ)^(5228/100000:ℝ) < 1 := by
  let v : ℝ := 964408/1000000
  have hp : 0 < v := by unfold v; norm_num
  have h₁ : v^200 * 2^10 ≤ 728553/1000000 := by unfold v; norm_num
  have h₂ : (728553/1000000:ℝ)^500 * 2^228 < 1 := by norm_num
  apply lt_of_pow_lt_pow_left₀ 100000 (by norm_num)
  rw [mul_pow,one_pow,← Real.rpow_natCast ((2:ℝ)^(5228/100000:ℝ)),
    ← Real.rpow_mul (by norm_num)]
  rw [show (5228/100000:ℝ) * (100000:ℕ) = (5228:ℕ) by norm_num, Real.rpow_natCast]
  calc
    _ = (v^200 * 2^10)^500 * 2^228 := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_assoc, ← pow_add]
    _ ≤ (728553/1000000:ℝ)^500 * 2^228 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₁ _) (by norm_num)
    _ < _ := h₂

def mainBudget : Budget where
  mode := .tight
  w := 0
  N := 36
  b := 85
  B := 103
  width := Or.inr rfl
  lift := by decide
  room := by decide
  starts := by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega
  time := by intro R hR Q hQ; norm_num; omega

noncomputable def mainCadence : Cadence (964407/1000000) where
  c := mainBudget
  V := 22
  C := 112
  lo := by decide
  hi := by decide
  room := by decide
  nesting := by decide
  initial := by norm_num
  upper := by norm_num [Budget.price,mainBudget]
  lower := by norm_num [Budget.price,mainBudget]
  tangent := ⟨21, by decide⟩

theorem avoidance (r : ℝ) (hr : 964407/1000000 < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ R X : ℕ,
      (((Icc 1 X).filter (Descent.Avoids R (112*(X.log2+1)))).card:ℝ) ≤
        K * X * r^R :=
  mainCadence.avoidance flexible r (by simpa [mainCadence,Budget.price,mainBudget] using hr)

theorem ordinary : ∃ K : ℝ, 0 < K ∧ ∀ B > 0, ∀ X : ℕ,
    (stalled 112 B X).card * (B:ℝ)^(5228/100000:ℝ) ≤ K * X := by
  apply mainCadence.ordinary flexible _ (by norm_num)
  rw [show mainCadence.c.w = 0 from rfl, Nat.cast_zero, div_zero, add_zero]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) paced_gain

/-- The longer schedule for ordinary Collatz. -/
theorem descent : ∃ K : ℝ, 0 < K ∧ ∀ B > 0, ∀ X : ℕ,
    (((Icc 1 X).filter fun n => ∀ j, 84*j ≤ 15344*(X.log2+1) →
      B < collatz^[j] n).card:ℝ) * (B:ℝ)^(5228/100000:ℝ) ≤ K * X := by
  obtain ⟨K,hK,h⟩ := ordinary
  refine ⟨K,hK,fun B hB X => ?_⟩
  specialize h B hB X
  unfold stalled at h
  rwa [← Nat.mul_assoc, show (137:ℕ)*112 = 15344 by decide] at h

end Collatz.Barrier.Strong.Factor.Tight
