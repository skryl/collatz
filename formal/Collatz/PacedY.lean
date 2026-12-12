import Collatz.PacedRapid
import Collatz.YTall

/-!
# The leading exponent with a shorter deadline

The translated input `UniformRate` has base 0.965374. Its variable
allowance pays for 43 local stages within 48R steps. The outer
calibration adds a reserve for all larger ranks.
-/

namespace Collatz.Barrier.Strong.Y

open Finset Plan.Paced
open scoped Classical

theorem flexible_of_uniform (h : UniformRate) : Flexible .short (965374/1000000) := by
  obtain ⟨K,hK,h⟩ := h
  refine ⟨K,hK,?_⟩
  intro k m G lo hk hk' hg
  apply le_trans _ (h k m G lo hk hk' hg)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro n hn
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨h₁,h₂⟩

/-- Keep a strict margin in the local base for later applications. -/
theorem paced_gain : (96537405/100000000:ℝ) * (2:ℝ)^(1271/25000:ℝ) < 1 := by
  let v : ℝ := 96537405/100000000
  have hp : 0 < v := by unfold v; norm_num
  have h₁ : v^20 * 2 ≤ 98842201/100000000 := by unfold v; norm_num
  have h₂ : (98842201/100000000:ℝ)^125 ≤ 233239/1000000 := by norm_num
  have h₃ : (233239/1000000:ℝ)^10 * 2^21 < 1 := by norm_num
  have h₄ : v^2500 * 2^125 ≤ 233239/1000000 := by
    calc
      _ = (v^20 * 2)^125 := by rw [mul_pow, ← pow_mul]
      _ ≤ (98842201/100000000:ℝ)^125 := pow_le_pow_left₀ (by positivity) h₁ _
      _ ≤ _ := h₂
  apply lt_of_pow_lt_pow_left₀ 25000 (by norm_num)
  rw [mul_pow,one_pow,← Real.rpow_natCast ((2:ℝ)^(1271/25000:ℝ)),
    ← Real.rpow_mul (by norm_num)]
  rw [show (1271/25000:ℝ) * (25000:ℕ) = (1271:ℕ) by norm_num, Real.rpow_natCast]
  calc
    _ = (v^2500 * 2^125)^10 * 2^21 := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_assoc, ← pow_add]
    _ ≤ (233239/1000000:ℝ)^10 * 2^21 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₄ _) (by norm_num)
    _ < _ := h₃

def mainBudget : Budget where
  mode := .short
  w := 0
  N := 69
  b := 43
  B := 48
  width := Or.inr rfl
  lift := by decide
  room := by decide
  starts := by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega
  time := by intro R hR Q hQ; norm_num [Plan.Paced.Mode.extra]; omega

noncomputable def mainCadence : Cadence (965374/1000000) where
  c := mainBudget
  V := 62
  C := 64
  lo := by decide
  hi := by decide
  room := by decide
  nesting := by decide
  initial := by norm_num
  upper := by norm_num [Budget.price,mainBudget]
  lower := by norm_num [Budget.price,mainBudget]
  tangent := ⟨25, by decide⟩

/-- Any certified schedule gives the base exponent less its
fractional cost in bits per target digit. -/
theorem paced_power (h : UniformRate) (s : Cadence (965374/1000000))
    (hm : s.c.mode = .short) (a : ℝ) (ha : 0 < a) (he : a + 1/(s.c.w:ℝ) ≤ 1271/25000) :
    ∃ K : ℝ, 0 < K ∧ ∀ B > 0, ∀ X : ℕ,
      (stalled s.C B X).card * (B:ℝ)^a ≤ K * X := by
  apply s.ordinary (by rw [hm]; exact flexible_of_uniform h) a ha
  exact lt_of_le_of_lt (mul_le_mul (by norm_num)
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) he) (by positivity) (by norm_num))
    paced_gain

theorem paced_avoidance (h : UniformRate) (r : ℝ) (hr : 965374/1000000 < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ R X : ℕ,
      (((Icc 1 X).filter (Descent.Avoids R (64*(X.log2+1)))).card:ℝ) ≤
        K * X * r^R :=
  mainCadence.avoidance (flexible_of_uniform h) r (by simpa [mainCadence,Budget.price,mainBudget] using hr)

theorem paced_ordinary (h : UniformRate) :
    ∃ K : ℝ, 0 < K ∧ ∀ B > 0, ∀ X : ℕ,
      (stalled 64 B X).card * (B:ℝ)^(1271/25000:ℝ) ≤ K * X :=
  paced_power h mainCadence rfl _ (by norm_num) (by norm_num [mainCadence,mainBudget])

end Collatz.Barrier.Strong.Y
