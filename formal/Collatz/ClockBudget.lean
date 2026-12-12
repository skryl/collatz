import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A square-root error budget across a contracting rank step -/

namespace Collatz.Clock

/-- The reciprocal square-root loss at the current rank is paid by
the increase in the budget at any sufficiently contracted next rank. -/
theorem sqrt_budget {A C : ℝ} (ha : 1 < A) (hc : 0 < C) :
    ∃ D : ℝ, 0 < D ∧ ∀ x y : ℝ, 0 < y → y ≤ (1 - 1/A)*x →
      C / Real.sqrt x ≤ D / Real.sqrt y - D / Real.sqrt x := by
  have ha0 : 0 < A := zero_lt_one.trans ha
  have hp : 0 < 1 - 1/A := sub_pos.mpr ((div_lt_one ha0).mpr ha)
  let q := Real.sqrt (1 - 1/A)
  have hq : 0 < q := Real.sqrt_pos.mpr hp
  have hq1 : q < 1 := by
    simpa [q] using Real.sqrt_lt_sqrt hp.le (sub_lt_self 1 (one_div_pos.mpr ha0))
  let D := C * q / (1 - q)
  have hden : 0 < 1 - q := sub_pos.mpr hq1
  have hd : 0 < D := div_pos (mul_pos hc hq) hden
  have he : (C + D) * q = D := by
    dsimp only [D]
    field_simp
    ring
  refine ⟨D, hd, ?_⟩
  intro x y hy hyx
  have hx : 0 < x := pos_of_mul_pos_right (hy.trans_le hyx) hp.le
  have hs : Real.sqrt y ≤ q * Real.sqrt x := by
    rw [show q = Real.sqrt (1 - 1/A) from rfl, ← Real.sqrt_mul hp.le]
    exact Real.sqrt_le_sqrt hyx
  rw [le_sub_iff_add_le, ← add_div, div_le_div_iff₀
    (Real.sqrt_pos.mpr hx) (Real.sqrt_pos.mpr hy)]
  calc
    (C + D) * Real.sqrt y ≤ (C + D) * (q * Real.sqrt x) :=
      mul_le_mul_of_nonneg_left hs (add_pos hc hd).le
    _ = D * Real.sqrt x := by rw [← mul_assoc, he]

end Collatz.Clock
