import Collatz.SlopeImage

/-!
# Trace, orbit and cycle consequences of a joint image estimate
-/

namespace Collatz.Barrier.Strong.Slope

open Finset Filter Trace Topology

theorem projection (t k : ℕ) :
    (imageSet t (2^k)).card ≤ (jointImage t 1 k).card := by
  have hsub : imageSet t (2^k) ⊆ (jointImage t 1 k).image Prod.fst := by
    intro y hy
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hy
    have hm : n ∈ Ico 1 (1+2^k) := by
      obtain ⟨hl,hh⟩ := mem_Icc.mp hn
      exact mem_Ico.mpr ⟨hl,by omega⟩
    exact mem_image.mpr ⟨_, mem_image.mpr ⟨n,hm,rfl⟩,rfl⟩
  exact (card_le_card hsub).trans card_image_le

/-- An image bound along a linear schedule with room for the square root term. -/
structure TraceBound (L : ℕ → ℕ) (v : ℝ) : Prop where
  length : ∀ k, L k ≤ 24*(k+1)
  half : (2:ℝ)^(1/2:ℝ) < v
  uniform : ∃ K : ℝ, 0 < K ∧ ∀ k s : ℕ, ((jointImage (L k) s (k+2)).card:ℝ) ≤ K*v^(k+2)

variable {L : ℕ → ℕ} {v : ℝ}

private theorem TraceBound.auxiliary_cost (q : TraceBound L v) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ,
      (L k : ℝ) * Nat.sqrt (2^(k+1)) ≤ C * v^k := by
  have h : (2:ℝ)^(1/2:ℝ) < v := q.half
  obtain ⟨K,hK,hb⟩ := absorb _ _ (by positivity) h 1
  refine ⟨48*K, by positivity, fun k => ?_⟩
  have hl : (L k : ℝ) ≤ 24*((k:ℝ)+1) := by
    exact_mod_cast q.length k
  apply (mul_le_mul hl (sqrt_rank k) (Nat.cast_nonneg _) (by positivity)).trans
  rw [Real.rpow_add (by norm_num), Real.rpow_one,
    Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  calc
    _ = 48 * (((k:ℝ)+1)^1 * ((2:ℝ)^(1/2:ℝ))^k) := by ring
    _ ≤ 48 * (K*v^k) :=
      mul_le_mul_of_nonneg_left (hb k) (by norm_num)
    _ = _ := by rw [mul_assoc]

/-- Cost of retaining the terminal values and computing a single test depth.
This does not bound the cost of evaluating each comparison. -/
theorem TraceBound.budget (q : TraceBound L v) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ,
      (octaveBudget L k : ℝ) ≤ C*v^k := by
  have hv : 0 < v := lt_trans (by positivity) q.half
  obtain ⟨K,hK,hb⟩ := q.uniform
  obtain ⟨A,hA,ha⟩ := q.auxiliary_cost
  refine ⟨K*v^2+A,by positivity,fun k => ?_⟩
  rw [octaveBudget, Nat.cast_add, Nat.cast_mul, add_mul]
  apply add_le_add _ (ha k)
  apply (Nat.cast_le.mpr (projection (L k) (k+2))).trans
  apply (hb k 1).trans_eq
  rw [pow_add]
  ring

theorem TraceBound.saving (q : TraceBound L v) {u : ℝ} (hu : v < 2^u) :
    Tendsto (fun k : ℕ => (octaveBudget L k : ℝ) /
      (2:ℝ)^(u*k)) atTop (𝓝 0) := by
  have hv : 0 < v := lt_trans (by positivity) q.half
  obtain ⟨C,hC,hb⟩ := q.budget
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by positivity : (0:ℝ) ≤ v/2^u)
    ((div_lt_one (by positivity)).mpr hu)).const_mul C
  rw [mul_zero] at ht
  apply squeeze_zero (fun k => by positivity) _ ht
  intro k
  rw [Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), div_pow, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (hb k) (by positivity)

/-- The two finite-comparison conditions remain equivalent to convergence
at the shorter schedule, and both use the smaller exponential budget. -/
theorem TraceBound.traces (q : TraceBound L v) :
    (∃ C : ℝ, 0 < C ∧ ∀ k : ℕ,
      ((retainedValues L k).card:ℝ) ≤ C*v^k ∧
      ∀ M : ℕ, M.log2 = k →
        (compressedDepth (L k) M : ℝ) ≤ C*v^k) ∧
    ((CompressedStability L ∧ CompressedIntervals L) ↔ Conjecture) := by
  obtain ⟨C,hC,hb⟩ := q.budget
  refine ⟨⟨C,hC,fun k => ⟨?_,?_⟩⟩, compressed_criterion_iff _⟩
  · exact (Nat.cast_le.mpr (retainedValues_le_budget _ _)).trans (hb k)
  · rintro M rfl
    exact (Nat.cast_le.mpr (compressedDepth_le_budget _ _)).trans (hb _)


/-- Visits by an orbit segment with no repeated term. -/
theorem visits {T : ℕ → ℕ} (images : ∃ K : ℝ, 0 < K ∧ ∀ k s : ℕ,
    ((jointImage (T k) s k).card:ℝ) ≤ K*v^k) :
    ∃ K : ℝ, 0 < K ∧ ∀ x L s k : ℕ,
      Set.InjOn (fun i : ℕ => shortcut^[i] x) {i : ℕ | i < L} →
      (((range L).filter fun i => shortcut^[i] x ∈ Ico s (s+2^k)).card : ℝ) ≤
        K*v^k + ↑(T k : ℕ) := by
  obtain ⟨K,hK,h⟩ := images
  refine ⟨K,hK,fun x L s k hs => ?_⟩
  apply (Nat.cast_le (α := ℝ) |>.mpr (simple_visits x L (T k) s k hs)).trans
  rw [Nat.cast_add]
  exact add_le_add (h k s) le_rfl

/-- Periodic points from all cycles can be counted together. -/
theorem periodic {T : ℕ → ℕ} (images : ∃ K : ℝ, 0 < K ∧ ∀ k s : ℕ,
    ((jointImage (T k) s k).card:ℝ) ≤ K*v^k) :
    ∃ K : ℝ, 0 < K ∧ ∀ (A : Finset ℕ) (s k : ℕ), A ⊆ Ico s (s+2^k) →
      (∀ x ∈ A, ∃ j : ℕ, 0 < j ∧ shortcut^[j] x = x) →
      (A.card : ℝ) ≤ K*v^k := by
  obtain ⟨K,hK,h⟩ := images
  refine ⟨K,hK,fun A s k ha hp => ?_⟩
  apply le_trans _ (h k s)
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun n => (shortcut^[T k] n, oddInputs (T k) n))
  · exact fun x hx => mem_image.mpr ⟨x,ha hx,rfl⟩
  · exact fun _ hx _ hy he => periodic_inj A (T k) hp hx hy (congrArg Prod.fst he)

end Collatz.Barrier.Strong.Slope
