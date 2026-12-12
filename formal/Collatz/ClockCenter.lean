import Collatz.ClockIteration

/-!
# Transporting a centered clock cutoff

On a central binary row the clock increment differs from the mean
rank loss by the centered odd count times the amplitude, plus a
bounded rank rounding term. Both errors fit the new square-root scale.
-/

namespace Collatz.Clock

/-- A bounded initial cutoff in square-root units stays bounded after
one central step, uniformly over the starting and child ranks. -/
theorem center_shift (a b T p : ℝ) (hp : 0 < p) :
    ∃ U : ℝ, ∀ x y k g z : ℝ, 1 ≤ x → x ≤ 4*y → k ≤ x →
      |g - k/2| ≤ p * Real.sqrt k → |y - (x - k + alpha*g)| ≤ 2 →
      -z ≤ rate a b * x + T*Real.sqrt x →
      -(z+(a*k+b*g)) ≤ rate a b * y + U*Real.sqrt y := by
  refine ⟨2 * (|T| + |amplitude a b| * p + 2 * |rate a b|), ?_⟩
  intro x y k g z hx hy hk hg he hz
  have hxy : Real.sqrt x ≤ 2 * Real.sqrt y := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by linarith only [hx, hy] : 0 ≤ y)]
    linarith only [hy]
  have hr : rate a b * drift = a+b/2 := div_mul_cancel₀ _ drift_pos.ne'
  have hid : a*k+b*g - rate a b*(x-y) =
      amplitude a b * (g-k/2) + rate a b * (y-(x-k+alpha*g)) := by
    unfold amplitude
    unfold drift at hr
    linarith only [congrArg (fun w : ℝ => w*k) hr]
  have ht := mul_le_mul_of_nonneg_right (le_abs_self T) (Real.sqrt_nonneg x)
  have h₁ : -(amplitude a b * (g-k/2)) ≤ |amplitude a b| * (p*Real.sqrt x) := by
    apply (neg_le_abs _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      (hg.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hk) hp.le)) (abs_nonneg _)
  have h₂ : -(rate a b * (y-(x-k+alpha*g))) ≤ |rate a b| * (2*Real.sqrt x) := by
    apply (neg_le_abs _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      (he.trans (by linarith only [Real.one_le_sqrt.mpr hx])) (abs_nonneg _)
  have h₃ := mul_le_mul_of_nonneg_left hxy
    (by positivity : 0 ≤ |T| + |amplitude a b| * p + 2 * |rate a b|)
  linarith only [hz, hid, ht, h₁, h₂, h₃]

end Collatz.Clock
