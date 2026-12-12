import Collatz.TraceChain
import Collatz.TracePath
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Inverse tests from maximal reciprocal sums

For each target y take the largest reciprocal sum of a chain of its
ancestors below a fixed ceiling M. Under universal convergence a new
odd target above one cannot occur earlier in a chain reaching it.
Appending that target pays for the extra term in the inverse inequality.
-/

namespace Collatz.Trace

open Finset

private noncomputable def mass (A : Finset ℕ) : ℝ := ∑ x ∈ A, (1 : ℝ) / x

private def Candidate (M y : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ range (M+1) ∧ Chain A ∧ ∀ x ∈ A, Precedes x y

private theorem has_maximum (M y : ℕ) :
    ∃ A : Finset ℕ, Candidate M y A ∧ ∀ B, Candidate M y B → mass B ≤ mass A := by
  classical
  let S := (range (M+1)).powerset.filter (Candidate M y)
  have mem (A : Finset ℕ) : A ∈ S ↔ Candidate M y A := by
    rw [show S = _ from rfl, mem_filter, mem_powerset]
    exact ⟨And.right, fun h => ⟨h.1, h⟩⟩
  have hs : S.Nonempty := ⟨∅, (mem ∅).mpr (by simp [Candidate, Chain])⟩
  obtain ⟨A, ha, hm⟩ := exists_max_image S mass hs
  exact ⟨A, (mem _).mp ha, fun B hb => hm B ((mem _).mpr hb)⟩

private noncomputable def maximizing (M y : ℕ) := Classical.choose (has_maximum M y)

private noncomputable def envelope (M y : ℕ) : ℝ := mass (maximizing M y)

private theorem admissible (M y : ℕ) : Candidate M y (maximizing M y) :=
  (Classical.choose_spec (has_maximum M y)).1

private theorem mass_le {M y : ℕ} {A : Finset ℕ} (h : Candidate M y A) :
    mass A ≤ envelope M y :=
  (Classical.choose_spec (has_maximum M y)).2 _ h

private theorem singleton_le {M y : ℕ} (hy : y ≤ M) (vy : Valid y) :
    1 / (y : ℝ) ≤ envelope M y := by
  have h : Candidate M y {y} := by
    simp [Candidate, Chain, vy, Precedes.refl, Nat.lt_succ_of_le hy]
  simpa only [mass, sum_singleton] using mass_le h

private theorem append_target {M y : ℕ} {A : Finset ℕ} (h : Candidate M y A)
    (hy : y ≤ M) (vy : Valid y) : Candidate M y (insert y A) := by
  have hh : ∀ z ∈ insert y A, Precedes z y := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact Precedes.refl _
    · exact h.2.2 z hz
  refine ⟨insert_subset (mem_range.mpr (Nat.lt_succ_of_le hy)) h.1, ⟨?_, ?_⟩, hh⟩
  · intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact vy
    · exact h.2.1.1 z hz
  · intro z hz w hw
    rcases mem_insert.mp hz with rfl | hz
    · exact Or.inr (hh w hw)
    rcases mem_insert.mp hw with rfl | hw
    · exact Or.inl (hh z hz)
    exact h.2.1.2 z hz w hw

private theorem envelope_step (hc : Conjecture) {M x y : ℕ}
    (vx : Valid x) (hy : y ≤ M) (vy : Valid y) (he : Edge x y) :
    3 * x * envelope M x + 3 / 16 ≤ (3 * x + 1) * envelope M y := by
  let A := maximizing M x
  have ha : Candidate M x A := admissible M x
  have hb : Candidate M y A :=
    ⟨ha.1, ha.2.1, fun z hz => (ha.2.2 z hz).trans (edge_precedes vx he)⟩
  have hm : envelope M x ≤ envelope M y := mass_le hb
  have hn : 0 ≤ envelope M y := (by positivity : 0 ≤ 1 / (y : ℝ)).trans (singleton_le hy vy)
  by_cases h : y ∈ A
  · have h₁ : y = 1 := by
      obtain ⟨k, hk, hxy⟩ := edge_precedes_pos vx he
      obtain ⟨n, hn⟩ := ha.2.2 y h
      by_contra hne
      apply high_not_periodic hc (x := y) (by unfold Valid at vy; omega)
        (show 0 < k + n by omega)
      rw [Function.iterate_add_apply, hn, hxy]
    have hl := singleton_le hy vy
    rw [show (y : ℝ) = 1 by exact_mod_cast h₁] at hl
    linarith only [hl, mul_le_mul_of_nonneg_left hm (show 0 ≤ 3 * (x : ℝ) by positivity)]
  · have hl : 1 / (y : ℝ) + envelope M x ≤ envelope M y := by
      have hi := mass_le (append_target hb hy vy)
      rw [mass, sum_insert h] at hi
      exact hi
    have hx₀ : 1 ≤ (x : ℝ) := by exact_mod_cast vx.1
    have hy₀ : 0 < (y : ℝ) := by exact_mod_cast vy.1
    have hg : 2 * ((y : ℝ) + 1) ≤ 3 * ((x : ℝ) + 1) := by exact_mod_cast edge_growth he
    have hs : (3 : ℝ) / 16 ≤ 3 * x * (1 / (y : ℝ)) := by
      rw [← mul_div_assoc, le_div_iff₀ hy₀]
      linarith
    linarith only [hn, hs, mul_le_mul_of_nonneg_left hl (show 0 ≤ 3 * (x : ℝ) by positivity)]

private noncomputable def envelopeTest (hc : Conjecture) (M : ℕ) : Test M where
  W _ y := if y ≤ M then y * envelope M y else 1
  c := 1
  pos := by norm_num
  floor := by
    intro t ht x hx vx
    split
    · next h =>
      have hx₀ : 0 < (x : ℝ) := by exact_mod_cast vx.1
      rw [mul_comm]
      exact (div_le_iff₀ hx₀).mp (singleton_le h vx)
    · exact le_rfl
  flow := by
    intro t ht x hx vx y hy vy he
    rw [ite_eq_left hx, ite_eq_left hy]
    linarith only [mul_le_mul_of_nonneg_left (envelope_step hc vx hy vy he)
      (show 0 ≤ (y : ℝ) by positivity)]

/-- One finite test has terminal ratio bounded by a single chain of
reciprocals, all of whose members reach the tested maximum. -/
theorem envelope_test (hc : Conjecture) {M : ℕ} (_hM : 1 < M) (hv : Valid M) :
    ∃ (P : Test M) (A : Finset ℕ), Chain A ∧ (∀ x ∈ A, Precedes x M) ∧
      P.ratio M M ≤ ∑ x ∈ A, (1 : ℝ) / x := by
  refine ⟨envelopeTest hc M, maximizing M M, (admissible M M).2.1,
    (admissible M M).2.2, ?_⟩
  have hm : (M : ℝ) ≠ 0 := by exact_mod_cast hv.1.ne'
  change (if M ≤ M then (M : ℝ) * envelope M M else 1) / (M * (1 : ℝ)) ≤ envelope M M
  rw [ite_eq_left le_rfl, mul_one, mul_div_cancel_left₀ _ hm]

end Collatz.Trace
