import Collatz.Safe
import Collatz.Sampling

/-!
# A structural dichotomy after finite deletion

A piece consisting only of multiples of three is a single doubling
ray. Every other piece contains synchronized blocks at every large
scale. No path witnessing a block needs a deleted vertex.
-/

namespace Collatz

theorem Rich.window {N x : Nat} (h : Rich N x) (L m r d : Nat)
    (hm : 0<m) (hd : 0<d) :
    ∃ M, ∀ X, M ≤ X → ∃ k, BlockWindow L m r d X k ∧
      ∀ i, i ≤ L → Tail N x (r+m*k+i) := by
  obtain ⟨a,_,hu,hs,ht⟩ := h.target
  obtain ⟨K,_,_,_,H⟩ := block_route L m r d hm hd
  refine ⟨K*a,?_⟩
  intro X hX
  obtain ⟨k,t,hw,_,he⟩ := H a X (by omega) hX
  exact ⟨k,hw,fun i hi => ht.trans (hs.tail (Reaches.of_eq (he i hi))).symm⟩

/-- The same conclusion with a bounded-ratio window on a prescribed
set of indices. In particular one can use any positive upper density
automatic set via automatic_frequent. -/
theorem Rich.sample {N x : Nat} (h : Rich N x) {A : Nat → Prop}
    (ha : FrequentIntervals A) (L m r : Nat) (hm : 0<m) :
    ∃ W M, ∀ X, M ≤ X → ∃ k, Band A W X k ∧
      ∀ i, i ≤ L → Tail N x (r+m*k+i) := by
  obtain ⟨a,_,hu,hs,ht⟩ := h.target
  obtain ⟨W,_,K,_,_,_,H⟩ := ha.block L m r hm
  refine ⟨W,K*a,?_⟩
  intro X hX
  obtain ⟨k,t,hw,_,he⟩ := H a X (by omega) hX
  exact ⟨k,hw,fun i hi => ht.trans (hs.tail (Reaches.of_eq (he i hi))).symm⟩

theorem rich_iff_pair {N x : Nat} :
    Rich N x ↔ ∃ a, Tail N x a ∧ Tail N x (a+1) := by
  constructor
  · intro h
    obtain ⟨M,H⟩ := h.window 1 1 0 1 (by decide) (by decide)
    obtain ⟨k,_,hk⟩ := H M (Nat.le_refl _)
    exact ⟨_,hk 0 (by decide),hk 1 (by decide)⟩
  · rintro ⟨a,ha,hb⟩
    by_cases hu : a%3=0
    · exact ⟨_,hb,by omega⟩
    · exact ⟨_,ha,hu⟩

/-- Every surviving connected component is either one of the finitely
many thin rays or contains entire blocks on every progression at
every sufficiently large relative scale. -/
theorem tail_dichotomy {N x : Nat} (hx : N < x) :
    (∃ r, N < r ∧ r ≤ 2*N ∧ r%3=0 ∧ ∀ y, Tail N x y ↔ Ray r y) ∨
    (∀ L m r d, 0<m → 0<d → ∃ M, ∀ X, M ≤ X → ∃ k,
      BlockWindow L m r d X k ∧ ∀ i, i ≤ L → Tail N x (r+m*k+i)) := by
  by_cases h : Rich N x
  · exact .inr h.window
  · exact .inl (thin_ray hx h)

end Collatz
