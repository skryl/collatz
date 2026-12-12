import Collatz.ForcedCompatible
import Collatz.ForcedThreeDensity
import Collatz.ForcedFour

/-!
# Proportions of depths with three and four extra bits
-/

namespace Collatz.Carry.Forced

open Finset Function Filter Topology
open scoped Classical

/-- On more than one depth in 2373, counted through any positive
N, three additional bits suffice uniformly over all unit targets. -/
theorem three_bits {N : ℕ} (hN : 0 < N) :
    N < 2373 * count (fun j => bitsNeeded j ≤ worst j + 3) N :=
  three_density three_of_small cost_five cost_rate N hN

theorem four_count_eq (N : ℕ) : fourCount N =
    count (fun j => bitsNeeded j ≤ worst j + 4) N := by
  unfold fourCount count
  apply Finset.card_bij (fun i _ => i + 1)
  · intro i hi
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hi
    exact mem_anchors.mpr ⟨by omega,mem_range.mp h₁,h₂⟩
  · intro i _ j _ he
    omega
  · intro n hn
    obtain ⟨hl,hu,hm⟩ := mem_anchors.mp hn
    exact ⟨n-1,mem_filter.mpr ⟨mem_range.mpr (by omega),by rwa [Nat.sub_add_cancel hl]⟩,
      Nat.sub_add_cancel hl⟩

theorem four_bits_count {N : ℕ} (hN : 0 < N) :
    N < 59 * count (fun j => bitsNeeded j ≤ worst j + 4) N := by
  rw [← four_count_eq]
  exact four_bits hN

/-- Combine the counting result with the exact finite equivalence.
The time can be chosen after choosing any one of the counted depths. -/
theorem three_uniform {N : ℕ} (hN : 0 < N) :
    N < 2373 * count (fun j => ∀ t : ℕ, worst j + 3 ≤ t →
      ∀ y : ℕ, y%3 ≠ 0 → ∃ x : ℕ, x%3 ≠ 0 ∧ shortcut^[t] x = y ∧
        oddInputs t x = j ∧ Barrier.offset t x < 2^(worst j+3)) N := by
  refine (three_bits hN).trans_le (Nat.mul_le_mul_left _ (count_mono ?_))
  intro j _ _ hj t ht y hy
  obtain ⟨x,hx,he,ho,hb⟩ := (bits_test j).later (hj.trans ht) _ hy
  exact ⟨x,hx,he,ho,hb.trans_le (Nat.pow_le_pow_right (by decide) hj)⟩

end Collatz.Carry.Forced
