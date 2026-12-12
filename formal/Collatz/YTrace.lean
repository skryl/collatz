import Collatz.YImage

/-!
# The smaller trace budget at a shorter deadline
-/

namespace Collatz.Barrier.Strong.Y

open Finset Filter Trace Topology

theorem strict_gain : 1 - parityEntropy + 1/1260 < 1271/25000 := by
  linarith only [entropy_cost]

theorem image_gap :
    (1930748/1000000:ℝ) < (2:ℝ)^(parityEntropy - 1/1260) := by
  apply image_exponent.trans
  apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
  linarith only [entropy_cost]

private theorem projection (t k : ℕ) :
    (imageSet t (2^k)).card ≤ (jointImage t 1 k).card := by
  have hsub : imageSet t (2^k) ⊆ (jointImage t 1 k).image Prod.fst := by
    intro y hy
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hy
    have hm : n ∈ Ico 1 (1+2^k) := by
      obtain ⟨hl,hh⟩ := mem_Icc.mp hn
      exact mem_Ico.mpr ⟨hl,by omega⟩
    exact mem_image.mpr ⟨_, mem_image.mpr ⟨n,hm,rfl⟩,rfl⟩
  exact (card_le_card hsub).trans card_image_le

/-- The finite trace tests use this many shortcut steps at octave k. -/
def traceLength (k : ℕ) := (998*(k+2)+120)/121

private theorem auxiliary_cost :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ,
      (traceLength k : ℝ) * Nat.sqrt (2^(k+1)) ≤ C * (1930748/1000000:ℝ)^k := by
  have h : (2:ℝ)^(1/2:ℝ) < 1930748/1000000 :=
    (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)).trans_le image_min
  obtain ⟨K,hK,hb⟩ := absorb _ _ (by positivity) h 1
  refine ⟨48*K, by positivity, fun k => ?_⟩
  have hl : (traceLength k : ℝ) ≤ 24*((k:ℝ)+1) := by
    exact_mod_cast (show traceLength k ≤ 24*(k+1) by unfold traceLength; omega)
  apply (mul_le_mul hl (sqrt_rank k) (Nat.cast_nonneg _) (by positivity)).trans
  rw [Real.rpow_add (by norm_num), Real.rpow_one,
    Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  calc
    _ = 48 * (((k:ℝ)+1)^1 * ((2:ℝ)^(1/2:ℝ))^k) := by ring
    _ ≤ 48 * (K*(1930748/1000000:ℝ)^k) :=
      mul_le_mul_of_nonneg_left (hb k) (by norm_num)
    _ = _ := by rw [mul_assoc]

/-- Cost of retaining the terminal values and computing a single test depth.
This does not bound the cost of evaluating each comparison. -/
theorem trace_budget :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ,
      (octaveBudget traceLength k : ℝ) ≤ C*(1930748/1000000:ℝ)^k := by
  obtain ⟨K,hK,hb⟩ := images
  obtain ⟨A,hA,ha⟩ := auxiliary_cost
  refine ⟨K*(1930748/1000000:ℝ)^2+A,by positivity,fun k => ?_⟩
  rw [octaveBudget, Nat.cast_add, Nat.cast_mul, add_mul]
  apply add_le_add _ (ha k)
  apply (Nat.cast_le.mpr (projection (traceLength k) (k+2))).trans
  apply (hb _ _ _ (by unfold traceLength; omega)).trans_eq
  rw [pow_add]
  ring

/-- Even normalizing by the previous entropy base divided by 2^(1/1260)
gives convergence to zero, at the fixed linear schedule. -/
theorem trace_saving :
    Tendsto (fun k : ℕ => (octaveBudget traceLength k : ℝ) /
      (2:ℝ)^((parityEntropy - 1/1260)*k)) atTop (𝓝 0) := by
  obtain ⟨C,hC,hb⟩ := trace_budget
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by positivity : (0:ℝ) ≤ (1930748/1000000)/2^(parityEntropy-1/1260))
    ((div_lt_one (by positivity)).mpr image_gap)).const_mul C
  rw [mul_zero] at ht
  apply squeeze_zero (fun k => by positivity) _ ht
  intro k
  rw [Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), div_pow, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (hb k) (by positivity)

/-- The two finite-comparison conditions remain equivalent to convergence
at the shorter schedule, and both use the smaller exponential budget. -/
theorem traces :
    (∃ C : ℝ, 0 < C ∧ ∀ k : ℕ,
      ((retainedValues traceLength k).card:ℝ) ≤ C*(1930748/1000000:ℝ)^k ∧
      ∀ M : ℕ, M.log2 = k →
        (compressedDepth (traceLength k) M : ℝ) ≤ C*(1930748/1000000:ℝ)^k) ∧
    ((CompressedStability traceLength ∧ CompressedIntervals traceLength) ↔ Conjecture) := by
  obtain ⟨C,hC,hb⟩ := trace_budget
  refine ⟨⟨C,hC,fun k => ⟨?_,?_⟩⟩, compressed_criterion_iff _⟩
  · exact (Nat.cast_le.mpr (retainedValues_le_budget _ _)).trans (hb k)
  · rintro M rfl
    exact (Nat.cast_le.mpr (compressedDepth_le_budget _ _)).trans (hb _)

end Collatz.Barrier.Strong.Y
