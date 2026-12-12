import Collatz.BlockMass
import Collatz.BlockSpread

/-!
# Bounds independent of the choice of center

Taking the infimum lets each finite family use its own center. No minimizing
choice is needed to pass a one-step estimate through a conditional average.
-/

namespace Collatz.Block

noncomputable def minMass (S : Family) : ℝ := sInf (Set.range fun z => mass z S)

noncomputable def weight (S : Family) : ℝ := spread S + minMass S

theorem mass_nonneg (z : ℝ) (S : Family) : 0 ≤ mass z S :=
  Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

theorem minMass_nonneg (S : Family) : 0 ≤ minMass S := by
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨z, rfl⟩
  exact mass_nonneg z S

theorem minMass_le (z : ℝ) (S : Family) : minMass S ≤ mass z S := by
  apply csInf_le _ (Set.mem_range_self z)
  exact ⟨0, by rintro _ ⟨y, rfl⟩; exact mass_nonneg y S⟩

theorem minMass_approx (S : Family) : ∃ z, mass z S ≤ minMass S + 1 := by
  have h : minMass S < minMass S + 1 := by linarith
  obtain ⟨a, ⟨z, rfl⟩, hz⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _) h
  exact ⟨z, hz.le⟩

theorem weight_approx (S : Family) : ∃ z, spread S + mass z S ≤ weight S + 1 := by
  obtain ⟨z, h⟩ := minMass_approx S
  exact ⟨z, by unfold weight; linarith⟩

theorem fair_minMass_le (n : ℕ) (z : ℝ) (S : Family) :
    fair advance n minMass S ≤ (31/32)^n * mass z S + 32 * size S := by
  have hs (U : Family) : 0 ≤ size U := Nat.cast_nonneg _
  have hr (i : ℕ) : 0 ≤ (31/32 : ℝ)^i := by positivity
  suffices fair advance n minMass S ≤
      (31/32)^n * mass z S + 32 * (1 - (31/32 : ℝ)^n) * size S by
    linarith only [this, mul_nonneg (hr n) (hs S)]
  induction n generalizing S z with
  | zero => simpa using minMass_le z S
  | succ n ih =>
    have hr' : 0 ≤ 32 * (1 - (31/32 : ℝ)^n) :=
      mul_nonneg (by norm_num) (sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num)))
    have h (b : Bool) := mul_le_mul_of_nonneg_left (size_advance_le S b) hr'
    have hm := mul_le_mul_of_nonneg_left (mass_step z S) (hr n)
    rw [fair_succ, pow_succ]
    linarith only [hm, h false, h true, ih (center z false) (advance S false),
      ih (center z true) (advance S true)]

theorem weight_nonneg (S : Family) : 0 ≤ weight S :=
  add_nonneg (spread_nonneg S) (minMass_nonneg S)

theorem fair_weight_le : ∃ C : ℝ, 0 < C ∧ ∀ n S,
    fair advance n weight S ≤ C * (1 + size S + weight S) := by
  obtain ⟨C, hc, h⟩ := fair_spread_le
  refine ⟨2*C+32, by positivity, ?_⟩
  intro n S
  obtain ⟨z, hz⟩ := minMass_approx S
  have hs : 0 ≤ size S := Nat.cast_nonneg _
  have hm := (fair_minMass_le n z S).trans
    (add_le_add_left (mul_le_of_le_one_left (mass_nonneg z S)
      (pow_le_one₀ (by norm_num) (by norm_num))) _)
  have hh : spread S + size S + 2 * mass z S ≤ 2 * (1 + size S + weight S) := by
    unfold weight
    linarith only [hs, hz, spread_nonneg S]
  change fair advance n (fun x => spread x + minMass x) S ≤ _
  rw [fair_add_fun]
  have hw : minMass S ≤ weight S := le_add_of_nonneg_left (spread_nonneg S)
  linarith only [hm, hz, hw, weight_nonneg S, (h n S z).trans (mul_le_mul_of_nonneg_left hh hc.le)]

end Collatz.Block
