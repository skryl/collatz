import Collatz.PacedRapid
import Collatz.FactorTall

/-!
# The leading exponent with a shorter deadline

The translated input `UniformRate` has base 0.964589. Its variable
allowance pays for 37 local stages within 46R steps. The outer
calibration adds a reserve for all larger ranks.
-/

namespace Collatz.Barrier.Strong.Factor

open Finset Plan.Paced
open scoped Classical

theorem flexible_of_uniform (h : UniformRate) : Flexible .factor (964589/1000000) := by
  obtain ⟨K,hK,h⟩ := h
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
theorem paced_gain : (964590/1000000:ℝ) * (2:ℝ)^(5201/100000:ℝ) < 1 := by
  let v : ℝ := 964590/1000000
  have hp : 0 < v := by unfold v; norm_num
  have h₁ : v^200 * 2^10 ≤ 756574/1000000 := by unfold v; norm_num
  have h₂ : (756574/1000000:ℝ)^500 * 2^201 < 1 := by norm_num
  apply lt_of_pow_lt_pow_left₀ 100000 (by norm_num)
  rw [mul_pow,one_pow,← Real.rpow_natCast ((2:ℝ)^(5201/100000:ℝ)),
    ← Real.rpow_mul (by norm_num)]
  rw [show (5201/100000:ℝ) * (100000:ℕ) = (5201:ℕ) by norm_num, Real.rpow_natCast]
  calc
    _ = (v^200 * 2^10)^500 * 2^201 := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_assoc, ← pow_add]
    _ ≤ (756574/1000000:ℝ)^500 * 2^201 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₁ _) (by norm_num)
    _ < _ := h₂

def mainBudget : Budget where
  mode := .factor
  w := 0
  N := 30
  b := 37
  B := 46
  width := Or.inr rfl
  lift := by decide
  room := by decide
  starts := by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega
  time := by intro R hR Q hQ; norm_num; omega

noncomputable def mainCadence : Cadence (964589/1000000) where
  c := mainBudget
  V := 25
  C := 56
  lo := by decide
  hi := by decide
  room := by decide
  nesting := by decide
  initial := by norm_num
  upper := by norm_num [Budget.price,mainBudget]
  lower := by norm_num [Budget.price,mainBudget]
  tangent := ⟨20, by decide⟩

/-- Any certified schedule gives the base exponent less its
fractional cost in bits per target digit. -/
theorem paced_power (h : UniformRate) (s : Cadence (964589/1000000))
    (hm : s.c.mode = .factor) (a : ℝ) (ha : 0 < a) (he : a + 1/(s.c.w:ℝ) ≤ 5201/100000) :
    ∃ K : ℝ, 0 < K ∧ ∀ B > 0, ∀ X : ℕ,
      (stalled s.C B X).card * (B:ℝ)^a ≤ K * X := by
  apply s.ordinary (by rw [hm]; exact flexible_of_uniform h) a ha
  exact lt_of_le_of_lt (mul_le_mul (by norm_num)
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) he) (by positivity) (by norm_num))
    paced_gain

theorem paced_avoidance (h : UniformRate) (r : ℝ) (hr : 964589/1000000 < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ R X : ℕ,
      (((Icc 1 X).filter (Descent.Avoids R (56*(X.log2+1)))).card:ℝ) ≤
        K * X * r^R :=
  mainCadence.avoidance (flexible_of_uniform h) r (by simpa [mainCadence,Budget.price,mainBudget] using hr)

theorem paced_ordinary (h : UniformRate) :
    ∃ K : ℝ, 0 < K ∧ ∀ B > 0, ∀ X : ℕ,
      (stalled 56 B X).card * (B:ℝ)^(5201/100000:ℝ) ≤ K * X :=
  paced_power h mainCadence rfl _ (by norm_num) (by norm_num [mainCadence,mainBudget])

end Collatz.Barrier.Strong.Factor
