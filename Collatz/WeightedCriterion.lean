import Collatz.WeightedObstruction
import Collatz.EdgeTest

/-!
# A weighted test at the critical exponent

The weights are defined using binary scales in WeightScale.
The density extension identifies the corresponding real series.
-/
namespace Collatz

theorem proper_cut_weighted (hd : DenseComponents) {S : Nat → Prop} (hs : Invariant S)
    {x y : Nat} (hx : 0<x) (hy : 0<y) (h₁ : S x) (h₂ : ¬ S y) :
    ¬ WeightedFinite (Changes S) := by
  have h : CopiedColor S S (Changes S) := by
    refine ⟨hs,fun _ e => e,fun _ e _ => e,?_⟩
    intro n hn
    have he : S (2*n) ↔ S (2*n+1) := Classical.byContradiction hn
    exact ⟨hs.double _,he.symm.trans (hs.double _)⟩
  exact h.weighted_obstruction (hd.side hs hx h₁) (hd.side hs.compl hy h₂)

theorem OtherBasin.weighted {x : Nat} (h : OtherBasin x) (hd : DenseComponents) :
    ¬ WeightedFinite (EvenStart 1) := by
  obtain ⟨_,hx,_⟩ := h.1
  have hc : CopiedColor OtherBasin BasinPair (EvenStart 1) :=
    ⟨basin_invariant,fun _ he => he.1,fun _ e g => ⟨e,g⟩,basin_pair_copies⟩
  exact hc.weighted_obstruction (hd.side basin_invariant hx.pos.1 h)
    (hd.side basin_invariant.compl (by decide : 0<1) (fun e => e.2 .refl))

theorem rank_three_weighted (hd : DenseComponents) (ho : ∀ x, ¬ OtherBasin x)
    {x : Nat} (hx : 0<x) (hn : ¬ Reaches x 1) : ¬ WeightedFinite (EvenStart 3) := by
  have hc : CopiedColor Home Home (EvenStart 3) :=
    ⟨home_invariant,fun _ e => e,fun _ e _ => e,home_copies ho⟩
  exact hc.weighted_obstruction (hd.side home_invariant (by decide : 0<1) (.inr .refl))
    (hd.side home_invariant.compl hx (fun h => hn (h.resolve_left (Nat.ne_of_gt hx))))

theorem weighted_parity (hd : DenseComponents) : Conjecture ↔ WeightedFinite ParityTest := by
  constructor
  · exact fun h => weighted_empty (parity_empty h)
  · intro h x hx
    have ho : ∀ n, ¬ OtherBasin n :=
      fun _ e => e.weighted hd (h.subset (fun _ a => ⟨a.1,1,a.2,rfl⟩))
    exact Classical.byContradiction (fun hn => rank_three_weighted hd ho hx hn
      (h.subset (fun _ a => ⟨a.1,3,a.2,rfl⟩)))

theorem weighted_edges (hd : DenseComponents) : Conjecture ↔ WeightedFinite EdgeMiss := by
  constructor
  · exact fun h => weighted_empty (edge_empty h)
  · intro h x hx
    apply Classical.byContradiction
    intro hn
    exact edge_copies.weighted_obstruction
      (hd.side home_invariant (by decide : 0<1) (.inr .refl))
      (hd.side home_invariant.compl hx (fun e => hn (e.resolve_left (Nat.ne_of_gt hx)))) h

/-- Any schedule with a finite weighted error series proves
connectivity. No growth condition on the schedule is required. -/
theorem weighted_deadline (hd : DenseComponents) (deadline : Nat → Nat)
    (h : WeightedFinite (fun n => LateFace (deadline n) n)) : Conjecture :=
  (weighted_edges hd).mpr (h.subset (fun _ e => e.late _))

end Collatz
