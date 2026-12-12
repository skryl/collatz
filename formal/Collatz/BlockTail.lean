import Collatz.BlockStages

/-!
# The upper tail of balanced fusion

A nonempty family that has not fused contributes at least one extra
class. After the preliminary stages the excess estimate therefore gives
a bound of order (1 + log D) / sqrt N. The square-root form also includes
zero time, and an empty block is fused at every time.
-/

namespace Collatz
namespace Block

private theorem failure_le_excess (n : ℕ) (S : Family) (hS : S.Nonempty) :
    1 - fair advance n fused S ≤ fair advance n size S - 1 := by
  induction n generalizing S with
  | zero =>
    rw [fair_zero, fair_zero, size, fused]
    have h₁ : (1 : ℝ) ≤ S.card := by exact_mod_cast Finset.card_pos.mpr hS
    split
    · linarith
    · rename_i h
      have h₂ : (2 : ℝ) ≤ S.card := by exact_mod_cast (show 2 ≤ S.card by omega)
      linarith
  | succ n ih =>
    have h (b : Bool) : (advance S b).Nonempty := hS.image _
    rw [fair_succ, fair_succ]
    linarith only [ih _ (h false), ih _ (h true)]

private theorem empty_fused (n : ℕ) :
    fair advance n fused (initial 0 1) = 1 := by
  have e : initial 0 1 = ∅ := by simp [initial]
  rw [e]
  induction n with
  | zero => simp [fused]
  | succ n ih => rw [fair_succ]; simp [advance, ih]

private theorem failure_bounds (n : ℕ) (S : Family) :
    0 ≤ 1 - fair advance n fused S ∧ 1 - fair advance n fused S ≤ 1 := by
  constructor
  · exact sub_nonneg.mpr (fair_le advance n (fun T => by unfold fused; split <;> norm_num) S)
  · exact sub_le_self _ (fair_nonneg advance n (fun T => by unfold fused; split <;> norm_num) S)

private theorem tail_square :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 0 < m → ∀ D : ℕ, D ≤ 2 ^ (m ^ 2) →
      ∀ N : ℕ, Real.sqrt N * (1 - fair advance N fused (initial D 1)) ≤ C * (m : ℝ) ^ 2 := by
  obtain ⟨B, hB, h⟩ := stage_bounds
  let L : ℝ := 65 * (128 ^ 4 * 64)
  have hL : 0 < L := by unfold L; positivity
  refine ⟨2 * L + 2 * B, by positivity, ?_⟩
  intro m hm D hD N
  let t := 65 * (128 ^ 4 * (64 * m ^ 2))
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨hf, hu⟩ := failure_bounds N (initial D 1)
  by_cases hshort : N ≤ 2 * t
  · have h₁ : (1 : ℝ) ≤ ↑(2 * t : ℕ) := by exact_mod_cast (show 1 ≤ 2 * t by omega)
    have ht' : (t : ℝ) = L * (m : ℝ) ^ 2 := by unfold t L; push_cast; ring
    have hsq : Real.sqrt N ≤ ↑(2 * t : ℕ) := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      exact (Nat.cast_le.mpr hshort).trans (le_self_pow₀ h₁ (by decide))
    apply (mul_le_of_le_one_right (Real.sqrt_nonneg _) hu).trans
    apply hsq.trans
    push_cast
    rw [ht', ← mul_assoc, add_mul]
    exact le_add_of_nonneg_right (by positivity)
  by_cases hz : D = 0
  · rw [hz, empty_fused, sub_self, mul_zero]
    positivity
  have hinit : (initial D 1).Nonempty :=
    (Finset.nonempty_range_iff.mpr hz).image _
  let n := N - t
  have hn : 0 < n := by unfold n; omega
  have hN : N = t + n := by unfold n; omega
  have hsq : Real.sqrt N ≤ 2 * Real.sqrt n := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact_mod_cast (show N ≤ 2 ^ 2 * n by unfold n; omega)
  have hfinal := (h m hm D hD n hn).1
  change Real.sqrt n * (fair advance (t + n) size (initial D 1) - 1) ≤ _ at hfinal
  rw [← hN] at hfinal
  apply (mul_le_mul hsq (failure_le_excess N (initial D 1) hinit) hf (by positivity)).trans
  rw [mul_assoc, add_mul]
  apply le_add_of_nonneg_of_le (by positivity)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hfinal (by norm_num)

/-- The fair-chain tail, with no lower bounds on the time or width. -/
theorem block_tail :
    ∃ C : ℝ, 0 < C ∧ ∀ N D : ℕ,
      Real.sqrt N * (1 - fair advance N fused (initial D 1)) ≤
        C * (1 + (D.log2 : ℝ)) := by
  obtain ⟨C, hC, h⟩ := tail_square
  refine ⟨C * 4, by positivity, ?_⟩
  intro N D
  let m := D.log2.sqrt + 1
  have hm : 0 < m := Nat.succ_pos _
  have hD : D ≤ 2 ^ (m ^ 2) := by
    by_cases h0 : D = 0
    · rw [h0]; exact Nat.zero_le _
    exact ((Nat.log2_lt h0).mp (Nat.lt_succ_sqrt' D.log2)).le
  have hb : m ^ 2 ≤ 4 * (1 + D.log2) := by
    unfold m
    nlinarith [Nat.sqrt_le D.log2, Nat.sqrt_le_self D.log2]
  apply (h m hm D hD N).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hb) hC.le

end Block

/-- Among the positive representatives 1 through 2^N, the proportion
failing balanced merger has the same uniform upper tail. -/
theorem balancedMerger_tail :
    ∃ C : ℝ, 0 < C ∧ ∀ N D : ℕ,
      Real.sqrt N * (1 - (count (BalancedMerger N D) (2 ^ N) : ℝ) / 2 ^ N) ≤
        C * (1 + (D.log2 : ℝ)) := by
  obtain ⟨C, hC, h⟩ := Block.block_tail
  refine ⟨C, hC, ?_⟩
  intro N D
  rw [← Block.fair_fused_initial_mul, mul_div_cancel_right₀ _ (by positivity)]
  exact h N D

end Collatz
