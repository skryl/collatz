import Collatz.Consecutive
import Collatz.Copying

/-!
# Odd minimum deficit on three consecutive labels

If all three terminals lie in the same component the minimum is
zero or two. An odd minimum therefore has zero upper Banach density.
At an even start the two exterior labels have known half-labels.
This supplies the copying rule for a test of cycle basins.
-/
namespace Collatz

def OddRank (n : Nat) : Prop :=
  ∃ r : Nat, RankIs [n,n+1,n+2] r ∧ r%2=1

def EvenStart (r n : Nat) : Prop :=
  n%2=0 ∧ RankIs [n,n+1,n+2] r

def ParityTest (n : Nat) : Prop := n%2=0 ∧ OddRank n

theorem RankIs.start_pos {n d : Nat} (h : RankIs [n,n+1,n+2] d) : 0<n := by
  obtain ⟨s,hs,i,_⟩ := h.1
  exact hs.2 n (i (by simp))

theorem oddRank_iff (n : Nat) : OddRank n ↔
    RankIs [n,n+1,n+2] 1 ∨ RankIs [n,n+1,n+2] 3 := by
  constructor
  · rintro ⟨r,hr,ho⟩
    have hp := hr.start_pos
    have hl : r≤3 := hr.2 _ (rank_trivial (by simp [hp]))
    rcases (show r=1 ∨ r=3 by omega) with rfl|rfl
    · exact .inl hr
    · exact .inr hr
  · rintro (h|h)
    · exact ⟨1,h,rfl⟩
    · exact ⟨3,h,rfl⟩

theorem same_component_even {n : Nat} (h₁ : Linked n (n+1)) (h₂ : Linked n (n+2)) :
    ¬ OddRank n := by
  rintro ⟨r,hr,ho⟩
  have hp := h₁.pos.1
  have same (y) (hy : y∈[n,n+1,n+2]) : Linked n y := by
    simp at hy
    rcases hy with rfl|rfl|rfl
    · exact .refl hp
    · exact h₁
    · exact h₂
  by_cases hn : OtherBasin n
  · have := hr.2 _ (rank_other hn same)
    omega
  · have hi := Independent.pair hp h₁.pos.2 hn (fun h => hn (h.transfer h₁.symm)) (by omega)
    have hl : 2≤r := hi.rank_bound (by simp [List.cons_subset]) hr.1
    have := hr.2 _ (rank_component hp same)
    omega

theorem odd_rank_sparse : UniformlySparse OddRank := by
  apply ((sparse_separation 1).union (sparse_separation 2)).subset
  intro n hn
  by_cases h : Linked n (n+1)
  · exact .inr (fun g => same_component_even h g hn)
  · exact .inl h

theorem parity_sparse : UniformlySparse ParityTest :=
  odd_rank_sparse.subset (fun _ h => h.2)

theorem basin_invariant : Invariant OtherBasin :=
  fun _ hx => ⟨fun h => h.transfer (linked_step hx),fun h => h.transfer (linked_step hx).symm⟩

def BasinPair (n : Nat) : Prop := OtherBasin n ∧ OtherBasin (n+1)

private theorem rank_one_of_two {s : List Nat} {x y z : Nat} (hx : 0<x) (hn : ¬ OtherBasin x)
    (hy : OtherBasin y) (hz : OtherBasin z) (hi : x∈s) (hs : s ⊆ [x,y,z]) :
    RankIs s 1 := by
  refine ⟨((rank_single hx).append (hy.zero.append hz.zero)).restrict hs,fun d hd => ?_⟩
  exact (Independent.single hx hn).rank_bound (by simp [List.cons_subset,hi]) hd

/-- Both children copy the pair bit unless the three-label minimum
is exactly one at their even starting position. -/
theorem basin_pair_copies : CopiesExcept BasinPair (EvenStart 1) := by
  intro n h
  by_cases hn : n=0
  · subst n
    have h₁ : ¬ OtherBasin 1 := fun e => e.2 .refl
    simp [BasinPair,h₁]
  have bad : ¬ RankIs [2*n,2*n+1,2*n+2] 1 := fun e => h ⟨by omega,e⟩
  have left : OtherBasin (2*n) ↔ OtherBasin n := basin_invariant.double _
  have right : OtherBasin (2*n+2) ↔ OtherBasin (n+1) := by
    rw [← Nat.mul_succ]
    exact basin_invariant.double _
  have h₁ (a : ¬ OtherBasin (2*n)) (b : OtherBasin (2*n+1)) (c : OtherBasin (2*n+2)) :
      False := bad (rank_one_of_two (by omega : 0<2*n) a b c (by simp) (fun _ e => e))
  have h₂ (a : OtherBasin (2*n)) (b : ¬ OtherBasin (2*n+1)) (c : OtherBasin (2*n+2)) :
      False := bad (rank_one_of_two (by omega : 0<2*n+1) b a c (by simp) (by simp [List.cons_subset]))
  have h₃ (a : OtherBasin (2*n)) (b : OtherBasin (2*n+1)) (c : ¬ OtherBasin (2*n+2)) :
      False := bad (rank_one_of_two (by omega : 0<2*n+2) c a b (by simp) (by simp [List.cons_subset]))
  unfold BasinPair
  rw [Nat.add_assoc (2*n) 1 1]
  grind

/-- When all components have capacity two, one visible color split
forces rank three. -/
theorem switch_rank_three {S : Nat → Prop} (h : Invariant S)
    (ho : ∀ x, ¬ OtherBasin x) {n : Nat} (hp : 0<n) (hc : Changes S n) :
    RankIs [n,n+1,n+2] 3 := by
  have ne : ¬ Linked n (n+1) := fun e => hc (e.iff_of_invariant h)
  have hv : VertexSet [n,n+1,n+2] := ⟨by simp <;> omega,by simp [hp]⟩
  apply (rank_independent_iff hv).mpr
  refine ⟨hv.1,fun x hx => ⟨hv.2 x hx,ho x⟩,?_⟩
  intro a ha b hb c hcab hl hu he _
  simp at ha hb hcab
  rw [show a=n by omega,show b=n+1 by omega] at he
  exact ne he

end Collatz
