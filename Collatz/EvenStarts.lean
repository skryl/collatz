import Collatz.RankParity

/-!
# A summability criterion using only odd ranks at even starts

The standard library proof needs positive lower density for individual
components. The density extension proves this hypothesis. Rank one
handles the basins of other cycles, and rank three handles separation
when there are no such cycles.
-/
namespace Collatz

def DenseComponents : Prop := ∀ x, 0<x → LowerDensity (Linked x)

theorem ThreeBlockDensity.components (h : ThreeBlockDensity) : DenseComponents :=
  fun x hx => (h x hx).mono (fun _ e => e.1)

theorem DenseComponents.color (hd : DenseComponents) {S : Nat → Prop}
    (hs : Invariant S) {x : Nat} (hx : 0<x) (h : S x) : CellDensity S :=
  hs.cells ((hd x hx).mono (fun _ he => (he.iff_of_invariant hs).mp h))

theorem OtherBasin.rank_one_diverges {x : Nat} (h : OtherBasin x) (hd : DenseComponents) :
    ¬ HarmonicFinite (EvenStart 1) := by
  obtain ⟨_,hx,_⟩ := h.1
  apply basin_pair_copies.diverges
  · apply (hd.color basin_invariant hx.pos.1 h).transfer
    exact (sparse_switches basin_invariant).subset
      (fun _ e g => e.2 ⟨e.1,g.mp e.1⟩)
  · apply (hd.color basin_invariant.compl (by decide : 0<1) (fun h => h.2 .refl)).transfer
    exact sparse_zero.subset (fun _ e =>
      False.elim (e.2 (fun g => e.1 g.1)))

/-- The cut through 1 extended to the dummy index zero, so that
0 and 1 have the same color. -/
def Home (n : Nat) : Prop := n=0 ∨ Reaches n 1

theorem home_invariant : Invariant Home := by
  intro n hn
  simpa [Home,Nat.ne_of_gt hn,Nat.ne_of_gt (step_pos hn)] using reaches_one_invariant n hn

theorem home_copies (ho : ∀ x, ¬ OtherBasin x) : CopiesExcept Home (EvenStart 3) := by
  intro n h
  have hl := home_invariant.double n
  refine ⟨hl,Iff.trans ?_ hl⟩
  by_cases hn : n=0
  · subst n
    exact iff_of_true (.inr .refl) (.inl rfl)
  · exact Iff.symm (Classical.byContradiction fun e =>
      h ⟨by omega,switch_rank_three home_invariant ho (by omega) e⟩)

theorem rank_three_diverges (hd : DenseComponents) (ho : ∀ x, ¬ OtherBasin x)
    {x : Nat} (hx : 0<x) (hn : ¬ Reaches x 1) : ¬ HarmonicFinite (EvenStart 3) :=
  (home_copies ho).diverges (hd.color home_invariant (by decide : 0<1) (.inr .refl))
    (hd.color home_invariant.compl hx (fun h => hn (h.resolve_left (Nat.ne_of_gt hx))))

theorem no_other_iff_rank_one (hd : DenseComponents) :
    (∀ x, ¬ OtherBasin x) ↔ HarmonicFinite (EvenStart 1) := by
  constructor
  · intro ho
    apply harmonic_at_zero
    rintro n hn ⟨_,h⟩
    have hi := Independent.pair hn (by omega : 0<n+1) (ho n) (ho (n+1)) (by omega)
    have : 2≤1 := hi.rank_bound (by simp [List.cons_subset]) h.1
    omega
  · exact fun h _ hx => hx.rank_one_diverges hd h

/-- Even when alternative components are allowed, the test set
has zero upper Banach density. With positive component densities,
the full conjecture is equivalent to summability of this set. -/
theorem parity_criterion (hd : DenseComponents) :
    Conjecture ↔ HarmonicFinite ParityTest := by
  constructor
  · intro h
    apply harmonic_at_zero
    rintro n hn ⟨_,r,hr,ho⟩
    have he := hr.unique (conjecture_iff_rank_two.mp h n (n+1) (n+2) hn
      (by omega) (by omega) (by omega) (by omega) (by omega))
    omega
  · intro h x hx
    have hone : HarmonicFinite (EvenStart 1) := h.subset (fun _ he => ⟨he.1,1,he.2,rfl⟩)
    have hthree : HarmonicFinite (EvenStart 3) := h.subset (fun _ he => ⟨he.1,3,he.2,rfl⟩)
    have ho := (no_other_iff_rank_one hd).mpr hone
    exact Classical.byContradiction (fun hn => rank_three_diverges hd ho hx hn hthree)

end Collatz
