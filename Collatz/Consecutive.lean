import Collatz.Rank
import Collatz.HarmonicChanges

/-!
# Consecutive terminal triples

The finite sets in the minimum still range over the entire graph.
Only the choice of the three required vertices is restricted. The
positive-density hypothesis is discharged in the optional project.
-/
namespace Collatz

def Exceptional (n : Nat) : Prop := ¬ RankIs [n,n+1,n+2] 2

def ThreeBlockDensity : Prop := ∀ x, 0<x →
  LowerDensity (fun n => Linked x n ∧ Linked x (n+1) ∧ Linked x (n+2))

theorem Conjecture.harmonic (h : Conjecture) : HarmonicFinite Exceptional := by
  apply harmonic_at_zero
  intro n hn he
  exact he (conjecture_iff_rank_two.mp h n (n+1) (n+2) hn (by omega) (by omega)
    (by omega) (by omega) (by omega))

theorem OtherBasin.exceptions {x : Nat} (h : OtherBasin x) (hd : ThreeBlockDensity) :
    LowerDensity Exceptional := by
  obtain ⟨a,ha,_⟩ := h.1
  apply (hd x ha.pos.1).mono
  rintro n ⟨e,f,g⟩ hr
  have hz : RankAtMost [n,n+1,n+2] 0 := by
    apply rank_other h
    intro y hy
    simp at hy
    rcases hy with rfl|rfl|rfl <;> assumption
  exact Nat.not_succ_le_zero _ (hr.2 0 hz)

theorem switch_exception {S : Nat → Prop} (h : Invariant S)
    (ho : ∀ x, ¬ OtherBasin x) {n : Nat} (hc : Changes S n) : Exceptional n := by
  intro hr
  have hp : 0<n := by
    obtain ⟨s,hs,i,_⟩ := hr.1
    exact hs.2 n (i (by simp))
  have ne : ¬ Linked n (n+1) := fun e => hc (e.iff_of_invariant h)
  have hi : Independent [n,n+1,n+2] := by
    constructor
    · simp <;> omega
    · intro x hx
      simp at hx
      exact ⟨by omega,ho x⟩
    · intro a ha b hb c hc hl hu he _
      simp at ha hb hc
      rw [show a=n by omega,show b=n+1 by omega] at he
      exact ne he
  have hbound := hi.rank_bound (fun _ e => e) hr.1
  simp at hbound

/-- Under positive lower density of three-block starts in each
component, even a harmonically summable exceptional set forces
convergence for every positive integer. -/
theorem harmonic_criterion (hd : ThreeBlockDensity) :
    Conjecture ↔ HarmonicFinite Exceptional := by
  refine ⟨Conjecture.harmonic,?_⟩
  intro h
  have ho (x) : ¬ OtherBasin x := fun g => h.sparse (g.exceptions hd).upper
  let S := fun n => Reaches n 1
  have hf : HarmonicFinite (Changes S) :=
    h.subset (fun _ => switch_exception reaches_one_invariant ho)
  have yes : LowerDensity S := (hd 1 (by decide)).mono
    (fun _ he => (he.1.iff_of_invariant reaches_one_invariant).mp .refl)
  intro x hx
  apply Classical.byContradiction
  intro hn
  have no : LowerDensity (fun n => ¬ S n) := (hd x hx).mono
    (fun _ he g => hn ((he.1.iff_of_invariant reaches_one_invariant).mpr g))
  exact harmonic_changes reaches_one_invariant yes no hf

end Collatz
