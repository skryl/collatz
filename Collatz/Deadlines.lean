import Collatz.Sampling

/-!
# A density classification for synchronization by a fixed deadline

This result takes no input on the density of a particular component.
The reference and all other forms may meet at different endpoints
for different indices.
-/

namespace Collatz

theorem annular_units : Annular (fun z => z%3 ≠ 0 ∧ True) := by
  refine ⟨6,by decide,?_⟩
  intro L hL
  refine ⟨(List.range' L L).map (fun x => 3*x+1),
    map_distinct (List.nodup_range' 1) (by intro x _ y _ h; omega),by simp,?_⟩
  intro z hz
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
  obtain ⟨i,hi,rfl⟩ := List.mem_range'.mp hx
  simp only [Nat.one_mul]
  exact ⟨by omega,by omega,by omega,trivial⟩

/-- A positive fraction of *all* indices simultaneously satisfy the
mask and the given compatible family by one fixed ordinary deadline. -/
theorem FrequentIntervals.synchronize {A : Nat → Prop} (h : FrequentIntervals A)
    (L x m : Nat) (a b : Nat → Nat) (hm : 0 < m)
    (ha : ∀ i, i < L → 0 < a i) (hc : ∀ i, i < L → Compatible (a i) m) :
    ∃ B, LowerDensity (fun k => A k ∧ Synchronized L x m a b k B) := by
  obtain ⟨_,_,R⟩ := h.family L x m a b hm ha hc
  obtain ⟨B,H⟩ := (R.many (fun t k => steps t (x+m*k))
    (fun _ _ _ h => h.1) annular_units).lower
  refine ⟨B,H.mono ?_⟩
  rintro k ⟨_,hk,t,z,ht,_,he,hf⟩
  exact ⟨hk,fun i hi => steps_persist ((hf _ hi).trans he.symm) ht⟩

theorem synchronization_necessary {A : Nat → Prop} {L x m B : Nat} {a b : Nat → Nat}
    (h : UpperDensity (fun k => A k ∧ Synchronized L x m a b k B)) :
    UpperDensity A ∧ ∀ i, i < L → Compatible (a i) m := by
  refine ⟨h.mono (fun _ h => h.1),?_⟩
  intro i hi
  apply Classical.byContradiction
  intro hn
  obtain ⟨xs,hnd,hl,hxs⟩ := h.many (2^B+1)
  have := incompatible_count hn (b i) x B xs hnd
    (fun k hk => ⟨B,Nat.le_refl _,(hxs k hk).2 i hi⟩)
  omega

/-- Exact density criterion, allowing an arbitrary automatic restriction
on the parameter. Positivity on the right need only hold along a
subsequence, whereas the conclusion on the left holds at all large cutoffs. -/
theorem automatic_sync_iff {A : Nat → Prop} {base : Nat} (hb : 1 < base)
    (hA : EventuallyAutomatic base A) (L x m : Nat) (a b : Nat → Nat)
    (hm : 0 < m) (ha : ∀ i, i < L → 0 < a i) :
    (∃ B, LowerDensity (fun k => A k ∧ Synchronized L x m a b k B)) ↔
    UpperDensity A ∧ ∀ i, i < L → Compatible (a i) m := by
  constructor
  · rintro ⟨B,H⟩
    exact synchronization_necessary H.upper
  · rintro ⟨hd,hc⟩
    exact (automatic_frequent hb hA hd).synchronize L x m a b hm ha hc

/-- Placing a whole block in the component of x, using only indices
selected by the automaton. -/
theorem automatic_component {A : Nat → Prop} {b : Nat} (hb : 1 < b)
    (ha : EventuallyAutomatic b A) (hd : UpperDensity A)
    {x : Nat} (hx : 0 < x) (L m r : Nat) (hm : 0 < m) :
    ∃ W N, ∀ X, N ≤ X → ∃ k, Band A W X k ∧ ∀ i, i ≤ L → Linked x (r+m*k+i) := by
  obtain ⟨a,hxa,hu⟩ := component_mod hx 3 1 (by decide)
  obtain ⟨W,_,K,_,_,_,H⟩ := (automatic_frequent hb ha hd).block L m r hm
  refine ⟨W,K*a,?_⟩
  intro X hX
  obtain ⟨k,t,hk,_,he⟩ := H a X (by omega) hX
  refine ⟨k,hk,?_⟩
  intro i hi
  have hp := Nat.mul_pos hm (show 0 < k from Nat.lt_of_le_of_lt (Nat.zero_le _) hk.1)
  have h := (steps_reach t (r+m*k+i)).linked (by omega)
  rw [he i hi] at h
  exact hxa.trans h.symm

/-- Checking just one convergent number in each sufficiently late
selected block is enough. The chosen position may depend on the block. -/
theorem conjecture_iff_automatic_blocks {A : Nat → Prop} {b : Nat} (hb : 1 < b)
    (ha : EventuallyAutomatic b A) (hd : UpperDensity A)
    (L m r : Nat) (hm : 0 < m) :
    Conjecture ↔ ∃ N, ∀ k, N ≤ k → A k → ∃ i, i ≤ L ∧ Reaches (r+m*k+i) 1 := by
  constructor
  · intro h
    refine ⟨1,?_⟩
    intro k hk _
    exact ⟨0,Nat.zero_le _,h _ (by have := Nat.mul_pos hm hk; omega)⟩
  · rintro ⟨N,H⟩ x hx
    obtain ⟨_,M,hM⟩ := automatic_component hb ha hd hx L m r hm
    obtain ⟨k,⟨hl,_,hk⟩,he⟩ := hM (M+N) (by omega)
    obtain ⟨i,hi,hit⟩ := H k (by omega) hk
    exact ((he _ hi).iff_of_invariant reaches_one_invariant).mpr hit

end Collatz
