import Collatz.ClockLaw

/-!
# Positive lower bound for missing a bounded normalized deadline
-/

namespace Collatz.Clock

open Finset Filter Topology MeasureTheory ProbabilityTheory Collatz.Passage
open scoped Classical

noncomputable def missTest (P : ℕ → Prop) (s : ℕ → ℝ) (z : ℝ) (n : ℕ) : ℝ :=
  if P n ∧ s n ≤ -z then 0 else 1

variable {R : ℕ} {a b h : ℝ} {P : ℕ → Prop} {s : ℕ → ℝ}

theorem Additive.miss_test (hs : Additive R a b P s) : Test R a b (missTest P s) := by
  constructor
  · intro z n
    unfold missTest
    split <;> simp
  · intro z n hn
    have hi := hs.invariant n hn
    have he : (P n ∧ s n ≤ -z) ↔
        (P (shortcut n) ∧ s (shortcut n) ≤ -(z + (a + b * (n%2 : ℕ)))) := by
      by_cases hp : P n
      · rw [hs.shift n hn hp, hi, and_congr_right_iff]
        intro _
        constructor <;> intro h <;> linarith
      · simp [hp, mt hi.mpr hp]
    simp only [missTest, he]

private theorem strict_cdf {v : NNReal} (hv : v ≠ 0) (T : ℝ) :
    (gaussianReal 0 v).real (Set.Iic T) < 1 := by
  have hpos : 0 < (gaussianReal 0 v).real (Set.Ioi T) := by
    apply lt_of_le_of_ne measureReal_nonneg
    intro he
    have hm := gaussianReal_absolutelyContinuous' 0 hv
      ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp he.symm)
    rw [Real.volume_Ioi] at hm
    exact ENNReal.top_ne_zero hm
  rw [← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic] at hpos
  exact sub_pos.mp hpos

/-- The strict Gaussian upper tail gives a uniform density of misses,
even when all starts eventually satisfy the event. -/
theorem Additive.tail (hs : Additive R a b P s)
    (hz : ¬ P 0) (hh : h ∈ Set.Icc (0:ℝ) 1) (hp : Mean.HasDensity P h)
    (ha : amplitude a b ≠ 0) (T : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ Y₀ : ℕ, ∀ Y ≥ Y₀, ∀ z : ℝ,
      -z ≤ rate a b * bits Y + T * Real.sqrt (bits Y) →
        δ ≤ Passage.avg Y (missTest P s z) := by
  have hv := variance_pos ha
  let v : NNReal := ⟨variance a b, hv.le⟩
  have hv' : v ≠ 0 := ne_of_gt (show 0 < v from hv)
  let L := h * (gaussianReal 0 v).real (Set.Iic T)
  have hL : L < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_left measureReal_nonneg hh.2) (strict_cdf hv' T)
  obtain ⟨c, hc, hc'⟩ := exists_between hL
  have ht := tendsto_cdf_of_cos P (scale (rate a b) s) hh.1 hh.2 hv
    (hs.cos_limit hz hh hp) T
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually_lt_const hc)
  refine ⟨1-c, sub_pos.mpr hc', N+1, ?_⟩
  intro Y hY z hz'
  have hy : (0 : ℝ) < Y := Nat.cast_pos.mpr (by omega)
  have hsqrt : 0 < Real.sqrt (bits Y) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (bits_pos Y))
  have he := hN Y (by omega)
  refine (sub_le_sub_left he.le 1).trans ?_
  conv_lhs => lhs; rw [← div_self hy.ne']
  rw [← sub_div, Passage.avg]
  apply div_le_div_of_nonneg_right _ hy.le
  have hsum : (Y : ℝ) = ∑ _n ∈ range Y, (1 : ℝ) := by simp
  rw [hsum, ← sum_sub_distrib]
  apply sum_le_sum
  intro n _
  unfold missTest
  by_cases hn : P n ∧ s n ≤ -z
  · rw [ite_eq_left hn]
    have hm : scale (rate a b) s Y n ≤ T := by
      rw [scale, div_le_iff₀ hsqrt]
      linarith only [hn.2, hz']
    simp [hn.1, hm]
  · rw [ite_eq_right hn]
    split <;> simp

end Collatz.Clock
