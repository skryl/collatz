import Collatz.BranchRays
import Collatz.BranchLanding
import Collatz.MeanCoverage

/-!
# Terminal branch masses and the Collatz conjecture
-/

namespace Collatz.Branch

open Collatz.Mean Finset Filter Topology
open scoped Classical

theorem exists_masses :
    ∃ a : ℕ → ℝ, ∀ j, HasDensity (Member j) (a j) ∧ a j ∈ Set.Icc (0:ℝ) 1 := by
  have h (j : ℕ) : ∃ x : ℝ, HasDensity (Member j) x ∧ x ∈ Set.Icc (0:ℝ) 1 := by
    obtain ⟨x,hx,hd⟩ := target_density (root j)
    exact ⟨x,member_target j ▸ hd,hx⟩
  exact Classical.axiomOfChoice h

theorem pos_iff {j : ℕ} {x : ℝ} (hd : HasDensity (Member j) x) :
    0 < x ↔ ¬3 ∣ j+2 := by
  rw [member_target] at hd
  have he : 3 ∣ root j ↔ 3 ∣ j+2 := by
    rw [Nat.dvd_iff_mod_eq_zero,root_three,← Nat.dvd_iff_mod_eq_zero]
  rw [← he]
  constructor
  · intro hx h
    exact hx.ne' (tendsto_nhds_unique hd (triple_zero h))
  · exact fun h => hd.pos (target_positive_density h)

/-- The final missing estimate is an exhaustion by finite lower bounds. -/
theorem criterion {a : ℕ → ℝ} (ha : ∀ j, HasDensity (Member j) (a j)) :
    (∀ ε : ℝ, 0 < ε → ∃ J : ℕ, 1 - ε < ∑ j ∈ range J, a j) ↔ Conjecture := by
  obtain ⟨h,_,hu,he,hh,_⟩ := subcritical_coverage
  have ht := branch_sum ha hh
  constructor
  · intro heps
    apply he.mp
    apply le_antisymm hu
    by_contra! hlt
    obtain ⟨J,hJ⟩ := heps (1-h) (by linarith)
    have he' := density_mono (density_union ha (fun _ _ _ => unique) (range J)) hh
      (fun _ _ ⟨_,_,hm⟩ => member_reaches hm)
    linarith
  · intro hc ε hε
    rw [he.mpr hc] at ht
    exact (ht.tendsto_sum_nat.eventually (lt_mem_nhds (show 1-ε < (1:ℝ) by linarith))).exists

theorem terminal_mass :
    ∃ (h : ℝ) (a : ℕ → ℝ), HasDensity Reaches h ∧
      (∀ j, HasDensity (ReachesTarget (root j)) (a j)) ∧
      (∀ j, 0 < a j ↔ ¬3 ∣ j+2) ∧ HasSum a h ∧
      ((∀ ε : ℝ, 0 < ε → ∃ J : ℕ, 1-ε < ∑ j ∈ range J, a j) ↔ Conjecture) := by
  obtain ⟨h,_,_,_,hh,_⟩ := subcritical_coverage
  obtain ⟨a,ha⟩ := exists_masses
  have hd := fun j => (ha j).1
  exact ⟨h,a,hh,fun j => (member_target j) ▸ hd j,fun j => pos_iff (hd j),
    branch_sum hd hh,criterion hd⟩

end Collatz.Branch
