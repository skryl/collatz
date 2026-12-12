import Collatz.PhaseCoincidenceMass
import Collatz.PhaseFar
import Collatz.PhaseSame
import Collatz.BiasRates

/-!
# Comparing equality off the exact time change with finite diagonal sums

The estimates only truncate matched endpoints. Unmatched transient
orbits can carry positive density and need no tightness assumption.
-/

namespace Collatz.Phase

open Finset Function Filter Topology Mean Branch Clock
open scoped Classical

def Skew (k l n : ℕ) : Prop :=
  shortcut^[k] n = collatz^[l] n ∧ k + oddInputs k n ≠ l

noncomputable def skewRate (N k l : ℕ) : ℝ := (count (Skew k l) N : ℝ)/N

noncomputable def sameRate (N k l : ℕ) : ℝ :=
  (count (fun n => shortcut^[k] n = collatz^[l] n) N : ℝ)/N

noncomputable def indexRate (N k l : ℕ) : ℝ :=
  (count (fun n => k + oddInputs k n = l) N : ℝ)/N

theorem same_split (N k l : ℕ) :
    sameRate N k l = indexRate N k l + skewRate N k l := by
  unfold sameRate indexRate skewRate Skew
  have ht := Bias.count_separate (fun n => shortcut^[k] n = collatz^[l] n)
    (fun n => k+oddInputs k n=l) N
  have hx : (fun n => shortcut^[k] n = collatz^[l] n ∧ k+oddInputs k n=l) =
      (fun n => k+oddInputs k n=l) := by
    ext n
    refine ⟨And.right,fun h => ⟨?_,h⟩⟩
    rw [← h,Deadline.exact_time]
  rw [hx] at ht
  rw [← ht,Nat.cast_add,add_div]

theorem same_unaligned {k l : ℕ} (h : l < k ∨ 2*k < l) (N : ℕ) :
    sameRate N k l = skewRate N k l := by
  have hz : anchors (fun n => k + oddInputs k n = l) N = ∅ := by
    apply eq_empty_of_forall_notMem
    intro n hn
    have he := (mem_anchors.mp hn).2.2
    have := Clock.count_le k n
    omega
  rw [same_split,indexRate,count,hz,card_empty,Nat.cast_zero,zero_div,zero_add]

theorem skew_sum (N k l B : ℕ) :
    (count (fun n => Skew k l n ∧ shortcut^[k] n < B) N : ℝ)/N =
      ∑ y ∈ range B, (count (fun n => Skew k l n ∧ shortcut^[k] n = y) N : ℝ)/N := by
  let A := fun y => anchors (fun n => Skew k l n ∧ shortcut^[k] n = y) N
  have hd : Set.PairwiseDisjoint (range B : Set ℕ) A := by
    intro x _ y _ h
    apply disjoint_left.mpr
    intro n hnx hny
    exact h ((mem_anchors.mp hnx).2.2.2.symm.trans (mem_anchors.mp hny).2.2.2)
  have hs : anchors (fun n => Skew k l n ∧ shortcut^[k] n < B) N = (range B).biUnion A := by
    ext n
    simp only [A,mem_biUnion,mem_anchors,mem_range]
    constructor
    · rintro ⟨hl,hu,hp,h⟩
      exact ⟨_,h,hl,hu,hp,rfl⟩
    · rintro ⟨_,hs,h₁,h₂,hp,rfl⟩
      exact ⟨h₁,h₂,hp,hs⟩
  rw [count,hs,card_biUnion hd,Nat.cast_sum,sum_div]
  rfl

theorem skew_atom_error (N k l y : ℕ) :
    |(count (fun n => Skew k l n ∧ shortcut^[k] n = y) N : ℝ)/N -
      frequency (paired k l) N (Nat.pair y y)| ≤
       (count (fun n => shortcut^[k] n = y ∧ k + oddInputs k n = l) N : ℝ)/N := by
  rw [pair_frequency]
  have h₀ : count (fun n => Skew k l n ∧ shortcut^[k] n = y) N ≤
      count (fun n => shortcut^[k] n = y ∧ collatz^[l] n = y) N := by
    apply count_mono
    exact fun _ _ _ h => ⟨h.2,h.1.1.symm.trans h.2⟩
  have h₁ : count (fun n => shortcut^[k] n = y ∧ collatz^[l] n = y) N ≤
      count (fun n => Skew k l n ∧ shortcut^[k] n = y) N +
      count (fun n => shortcut^[k] n = y ∧ k + oddInputs k n = l) N := by
    refine le_trans ?_ (count_or_le _ _ _)
    apply count_mono
    intro n _ _ h
    by_cases he : k + oddInputs k n = l
    · exact .inr ⟨h.1,he⟩
    exact .inl ⟨⟨h.1.trans h.2.symm,he⟩,h.1⟩
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr h₀) (Nat.cast_nonneg N))),sub_le_iff_le_add',← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h₁) (Nat.cast_nonneg _)

theorem skew_tail {ε : ℝ} (he : 0 < ε) :
    ∃ A : ℕ, ∀ B ≥ A, ∀ᶠ N : ℕ in atTop, ∀ k l,
      |skewRate N k l -
        (count (fun n => Skew k l n ∧ shortcut^[k] n < B) N : ℝ)/N| < ε := by
  obtain ⟨A,hA⟩ := periodic_tail he
  refine ⟨A,?_⟩
  intro B hB
  filter_upwards [hA] with N hN k l
  rw [skewRate,← Bias.count_separate (Skew k l) (fun n => shortcut^[k] n < B),
    Nat.cast_add,add_div,add_sub_cancel_left,abs_of_nonneg (by positivity)]
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right (Nat.cast_le.mpr (count_mono ?_))
    (Nat.cast_nonneg N)) hN
  intro n _ _ h
  exact ⟨_,hB.trans (le_of_not_gt h.2),misaligned_periodic h.1.2 h.1.1,⟨l,h.1.1.symm⟩⟩

end Collatz.Phase
