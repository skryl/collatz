import Collatz.PacedRapid
import Collatz.XTall

/-!
# The leading exponent with a shorter deadline

The translated input `UniformRate` has base 0.9655. Its variable
allowance pays for 41 local stages within 45R steps. The outer
calibration adds a reserve for all larger ranks.
-/

namespace Collatz.Barrier.Strong.X

open Finset Plan.Paced
open scoped Classical

theorem flexible_of_uniform (h : UniformRate) : Flexible .full (9655/10000) := by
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
theorem paced_gain : (965501/1000000:ℝ) * (2:ℝ)^(1013/20000:ℝ) < 1 := by
  let v : ℝ := 965501/1000000
  have hp : 0 < v := by unfold v; norm_num
  have h₁ : v^20 * 2 ≤ 991025/1000000 := by unfold v; norm_num
  have h₂ : (991025/1000000:ℝ)^100 * 2 ≤ 81188/100000 := by norm_num
  have h₃ : (81188/100000:ℝ)^10 * 2^3 < 1 := by norm_num
  have h₄ : v^2000 * 2^101 ≤ 81188/100000 := by
    calc
      _ = (v^20 * 2)^100 * 2 := by
        rw [mul_pow, ← pow_mul, mul_assoc, ← pow_succ]
      _ ≤ (991025/1000000:ℝ)^100 * 2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₁ _) (by norm_num)
      _ ≤ _ := h₂
  apply lt_of_pow_lt_pow_left₀ 20000 (by norm_num)
  rw [mul_pow,one_pow,← Real.rpow_natCast ((2:ℝ)^(1013/20000:ℝ)),
    ← Real.rpow_mul (by norm_num)]
  rw [show (1013/20000:ℝ) * (20000:ℕ) = (1013:ℕ) by norm_num, Real.rpow_natCast]
  calc
    _ = (v^2000 * 2^101)^10 * 2^3 := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_assoc, ← pow_add]
    _ ≤ (81188/100000:ℝ)^10 * 2^3 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₄ _) (by norm_num)
    _ < _ := h₃

def mainBudget : Budget where
  mode := .full
  w := 0
  N := 90
  b := 41
  B := 45
  width := Or.inr rfl
  lift := by decide
  room := by decide
  starts := by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega
  time := by intro R hR Q hQ; norm_num [Plan.Paced.Mode.extra]; omega

noncomputable def mainCadence : Cadence (9655/10000) where
  c := mainBudget
  V := 80
  C := 64
  lo := by decide
  hi := by decide
  room := by decide
  nesting := by decide
  initial := by norm_num
  upper := by norm_num [Budget.price,mainBudget]
  lower := by norm_num [Budget.price,mainBudget]
  tangent := ⟨28, by decide⟩

/-- Any certified schedule gives the base exponent less its
fractional cost in bits per target digit. -/
theorem paced_power (h : UniformRate) (s : Cadence (9655/10000))
    (hm : s.c.mode = .full) (a : ℝ) (ha : 0 < a) (he : a + 1/(s.c.w:ℝ) ≤ 1013/20000) :
    ∃ K : ℝ, 0 < K ∧ ∀ B > 0, ∀ X : ℕ,
      (stalled s.C B X).card * (B:ℝ)^a ≤ K * X := by
  apply s.ordinary (by rw [hm]; exact flexible_of_uniform h) a ha
  exact lt_of_le_of_lt (mul_le_mul (by norm_num)
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) he) (by positivity) (by norm_num))
    paced_gain

theorem paced_avoidance (h : UniformRate) (r : ℝ) (hr : 9655/10000 < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ R X : ℕ,
      (((Icc 1 X).filter (Descent.Avoids R (64*(X.log2+1)))).card:ℝ) ≤
        K * X * r^R :=
  mainCadence.avoidance (flexible_of_uniform h) r (by simpa [mainCadence,Budget.price,mainBudget] using hr)

theorem paced_ordinary (h : UniformRate) :
    ∃ K : ℝ, 0 < K ∧ ∀ B > 0, ∀ X : ℕ,
      (stalled 64 B X).card * (B:ℝ)^(1013/20000:ℝ) ≤ K * X :=
  paced_power h mainCadence rfl _ (by norm_num) (by norm_num [mainCadence,mainBudget])

end Collatz.Barrier.Strong.X
