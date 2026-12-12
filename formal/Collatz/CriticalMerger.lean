import Collatz.BlockStages
import Collatz.BlockPositive
import Collatz.CriticalSchedule

/-!
# Merger abundance at every fixed critical coefficient

After a preliminary phase of length F m², use n bits for the bound on
the expected family size and weight, and a final n bits to merge the
remaining points. The constants may depend on the fixed coefficient
and the prefix fraction. They do not depend on the sample size.
-/

namespace Collatz

open Block

private def preliminaryFactor : ℕ := 65 * (128 ^ 4 * 64)

private theorem merger_probability (K : ℕ) :
    ∃ p : ℝ, 0 < p ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, 0 < n →
      ∀ m : ℕ, 0 < m → ((m ^ 2 : ℕ) : ℝ) ≤ K * Real.sqrt n →
      ∀ D : ℕ, D ≤ 2 ^ (m ^ 2) → ∀ N ≥ preliminaryFactor * m ^ 2 + 2 * n,
        p ≤ fair advance N fused (initial D 1) := by
  obtain ⟨C, hc, hs⟩ := stage_bounds
  obtain ⟨p, hp, n₀, hmerge⟩ := averaged_merger (1 + C * K) (C * K)
  refine ⟨p, hp, n₀, ?_⟩
  intro n hn₀ hn m hm hmk D hD N hN
  obtain ⟨hsize, hweight⟩ := hs m hm D hD n hn
  have hb : C * (m : ℝ)^2 ≤ C * K * Real.sqrt n := by
    rw [mul_assoc]
    push_cast at hmk
    exact mul_le_mul_of_nonneg_left hmk hc.le
  let t := 65 * (128 ^ 4 * (64 * m ^ 2))
  have htime : t + n + n ≤ N := by
    simpa only [show t = preliminaryFactor * m ^ 2 by
      unfold t preliminaryFactor; ring, add_assoc, ← two_mul] using hN
  apply le_trans _ (fair_fused_mono htime _)
  apply hmerge n hn₀ (t+n) _
  · have hr : 0 < Real.sqrt n := by positivity
    have hbound := (hsize.trans hb).trans_eq (mul_comm _ _)
    linarith only [le_of_mul_le_mul_left hbound hr]
  · exact hweight.trans hb

/-- A probability bounded below by p gives a fixed integer denominator
for the fraction of positive representatives. -/
private theorem fair_merger_count {D N a : ℕ} {p : ℝ}
    (hp : 1 ≤ a * p) (h : p ≤ fair advance N fused (initial D 1)) :
    2 ^ N ≤ a * count (BalancedMerger N D) (2 ^ N) := by
  have h₁ := hp.trans (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg a))
  have h₂ := mul_le_mul_of_nonneg_right h₁ (show (0 : ℝ) ≤ 2 ^ N by positivity)
  rw [one_mul, mul_assoc, fair_fused_initial_mul] at h₂
  exact_mod_cast h₂

theorem critical_merger_abundance (A : ℝ) (hA : 0 < A) :
    MergerAbundance (criticalWidth A) := by
  intro q hq
  obtain ⟨K, hs⟩ := critical_schedule A hA q hq preliminaryFactor
  obtain ⟨p, hp, n₀, hm⟩ := merger_probability K
  obtain ⟨a, ha⟩ := exists_nat_gt (1 / p)
  have ha₀ : 0 < a := by exact_mod_cast (show (0 : ℝ) < a from lt_trans (by positivity) ha)
  obtain ⟨X₀, hX⟩ := hs n₀
  refine ⟨a, X₀, ha₀, ?_⟩
  intro X hx
  obtain ⟨m, n, hm₁, hn₁, hnn, hwidth, hscale, htime⟩ := hX X hx
  exact fair_merger_count ((div_lt_iff₀ hp).mp ha).le
    (hm n hnn hn₁ m hm₁ hscale _ hwidth _ htime)

end Collatz
