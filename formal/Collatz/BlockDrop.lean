import Collatz.BlockPairs
import Collatz.PairPositive

/-!
# A uniform positive probability of losing a point

For a family with controlled spread and total deviation, pick two distinct
members and apply the positive pair merger estimate. The family with one of
them removed can only decrease in size. Restoring that point increases
the expected terminal size by at most the probability the pair survives.
-/

namespace Collatz.Block

open Finset

private theorem pair_cost_le {S : Family} {s t : Point}
    (hs : s ∈ S) (ht : t ∈ S) (hne : s ≠ t) (hq : t.1 ≤ s.1) (z : ℝ) :
    ((s.1 - t.1 : ℕ) : ℝ) +
      Pair.moment (s.1 - t.1, (s.2 : ℤ) - 3 ^ (s.1 - t.1) * t.2) ≤
      spread S + mass z S := by
  apply add_le_add
  · unfold spread
    rw [dite_eq_left (show S.Nonempty from ⟨s, hs⟩), Nat.cast_sub hq]
    exact sub_le_sub (Nat.cast_le.mpr (le_sup' Prod.fst hs))
      (Nat.cast_le.mpr (inf'_le Prod.fst ht))
  · apply (pair_moment_le_dev z s t hq).trans
    rw [← sum_pair hne]
    apply sum_le_sum_of_subset_of_nonneg
    · intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · exact hs
      · exact (mem_singleton.mp hu).symm ▸ ht
    · intro u _ _
      exact Real.sqrt_nonneg _

private theorem threshold_le_fourth {n K : ℕ} (hn : K + 1 ≤ n) :
    (K : ℝ) * Real.sqrt n ≤ (n : ℝ) ^ 4 := by
  have h₁ : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hK : (K : ℝ) ≤ n := by exact_mod_cast (show K ≤ n by omega)
  have hs : Real.sqrt n ≤ (n : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by
      simpa using pow_le_pow_right₀ h₁ (by decide : 1 ≤ 2)⟩
  calc
    _ ≤ (n : ℝ) * n := mul_le_mul hK hs (by positivity) (by positivity)
    _ ≤ _ := by rw [← sq]; exact pow_le_pow_right₀ h₁ (by decide)

/-- A family with at least two members loses at least p members in
expectation, for p depending only on K. -/
theorem size_drop (K : ℕ) :
    ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ S : Family, 2 ≤ S.card →
      ∀ z : ℝ, spread S + mass z S ≤ (K : ℝ) * Real.sqrt n →
        fair advance n size S ≤ size S - p := by
  obtain ⟨p, hp, n₀, hpair⟩ := Pair.positive_merger K
  refine ⟨min p 1, lt_min hp zero_lt_one, min_le_right _ _, n₀ + K + 1, ?_⟩
  intro n hn S hS z hcost
  obtain ⟨s, t, hs, ht, hne, hq⟩ :
      ∃ s t : Point, s ∈ S ∧ t ∈ S ∧ s ≠ t ∧ t.1 ≤ s.1 := by
    obtain ⟨s, t, hs, ht, hne⟩ := one_lt_card_iff.mp hS
    rcases le_total t.1 s.1 with h | h
    · exact ⟨s, t, hs, ht, hne, h⟩
    · exact ⟨t, s, ht, hs, hne.symm, h⟩
  let w := (s.1 - t.1, (s.2 : ℤ) - 3 ^ (s.1 - t.1) * t.2)
  have hw : (w.1 : ℝ) + Pair.moment w ≤ (K : ℝ) * Real.sqrt n :=
    (pair_cost_le hs ht hne hq z).trans hcost
  have hgap : (w.1 : ℝ) ≤ (K : ℝ) * Real.sqrt n :=
    (le_add_of_nonneg_right (show 0 ≤ Pair.moment w from Real.sqrt_nonneg _)).trans hw
  have hm : Pair.moment w ≤ (n : ℝ) ^ 4 :=
    (le_add_of_nonneg_left (Nat.cast_nonneg w.1)).trans
      (hw.trans (threshold_le_fourth (by omega)))
  have hap : apartMean n t s ≤ 1 - p := by
    have he : Pair.meanUnmerged n t.1 s.1 t.2 s.2 =
        Pair.meanUnmerged n t.1 (t.1 + (s.1 - t.1)) t.2 s.2 := by
      rw [Nat.add_sub_of_le hq]
    rw [apartMean_eq_meanUnmerged, he, Pair.meanUnmerged_eq_fair]
    exact hpair n (by omega) w hgap hm
  have hi := fair_size_insert_le n (S.erase s) s t (mem_erase.mpr ⟨hne.symm, ht⟩)
  rw [insert_erase hs] at hi
  have he : size (S.erase s) = size S - 1 := by
    rw [size, size, card_erase_of_mem hs, Nat.cast_sub (by omega), Nat.cast_one]
  have hle := fair_size_initial_bound n (S.erase s)
  rw [he] at hle
  linarith only [hi, hle, hap, min_le_left p 1]

end Collatz.Block
