import Collatz.CutTailClock
import Collatz.CutTailPeriod

/-!
# An unconditional estimate for the union of exceptional residual pairs
-/

namespace Collatz.Cut.Tail

open Finset Function Filter
open scoped Classical

open Clock

/-- Each relative count and residual is counted once, over all
positive depths through A and over ALL nonnegative bit lengths. -/
def exceptions (A U : ℕ) : Set (ℕ × ℕ) :=
  {p | p.1 ≤ U ∧ 2 < p.2 ∧ ∃ a : ℕ, 0 < a ∧ a ≤ A ∧ ∃ k, Observed a k p.1 p.2}

noncomputable def initial (M : ℕ) := ∑ x ∈ range M, shortcutVisit 1 x

private def result (x j : ℕ) := (oddInputs j x,shortcut^[j] x)

private noncomputable def early (M : ℕ) :=
  (range M).biUnion fun x => (range (shortcutVisit 1 x)).image (result x)

private noncomputable def late (M A N : ℕ) :=
  (range (2^(A+1))).biUnion fun i => (times A (M+i) N).image (result (M+i))

private theorem early_bound (M : ℕ) : (early M).card ≤ initial M := by
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro x _
  exact card_image_le.trans (card_range _).le

private theorem late_bound {M : ℕ} (hM : 0 < M) (A N : ℕ) :
    ((late M A N).card:ℝ) ≤ budget N A M := by
  have hl : (late M A N).card ≤ ∑ i ∈ range (2^(A+1)), (times A (M+i) N).card :=
    card_biUnion_le.trans (sum_le_sum (fun _ _ => card_image_le))
  apply (Nat.cast_le.mpr hl).trans
  rw [Nat.cast_sum]
  exact sum_bound hM _ _ _

private theorem cover {M : ℕ} (hm : ∀ x : ℕ, 0 < x → x < M → Reaches x) (A U : ℕ) :
    exceptions (A+1) U ⊆ ↑(early M ∪ late M A (horizon A U)) := by
  rintro ⟨u,w⟩ ⟨hu,hw,a,ha,hA,k,hk⟩
  change 2 < w at hw
  obtain ⟨x,j,hx,hb,hq,hz,ht⟩ := necessary ha hA (by omega) hk
  change u ≤ U at hu
  change shortcut^[j] x = w at hz
  change oddInputs j x = u at hq
  subst u w
  apply mem_union.mpr
  by_cases hl : x < M
  · exact Or.inl (mem_biUnion.mpr ⟨x,mem_range.mpr hl,mem_image.mpr
      ⟨j,mem_range.mpr (before_hit (hm x hx hl) hw),rfl⟩⟩)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hl)
  have he := time_bound hx hb hw hu
  exact Or.inr (mem_biUnion.mpr ⟨i,mem_range.mpr (by omega),
    mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr he,ht⟩,rfl⟩⟩)

theorem exceptions_finite (A U : ℕ) : (exceptions A U).Finite := by
  have h : exceptions A U ⊆ exceptions (A+1) U := by
    rintro p ⟨hu,hw,a,ha,hA,hk⟩
    exact ⟨hu,hw,a,ha,by omega,hk⟩
  exact (finite_toSet _).subset (h.trans (cover (@Phase.reaches_small) _ _))

theorem count_bound_of_check {M : ℕ} (hM : 0 < M)
    (hm : ∀ x : ℕ, 0 < x → x < M → Reaches x) (A U : ℕ) :
    ((exceptions (A+1) U).ncard : ℝ) ≤ initial M + budget (horizon A U) A M := by
  apply (Nat.cast_le.mpr (Set.ncard_le_ncard (cover hm A U) (finite_toSet _))).trans
  rw [Set.ncard_coe_finset]
  apply (Nat.cast_le.mpr (card_union_le _ _)).trans
  rw [Nat.cast_add]
  exact add_le_add (Nat.cast_le.mpr (early_bound _)) (late_bound hM _ _)

theorem verified_count (A U : ℕ) :
    ((exceptions (A+1) U).ncard : ℝ) ≤ initial 8194 + budget (horizon A U) A 8194 :=
  count_bound_of_check (by decide) (@Phase.reaches_small) A U

end Collatz.Cut.Tail
