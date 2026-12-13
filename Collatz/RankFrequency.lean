import Collatz.EvenStarts

/-!
# Global frequency tests from the unordered triples

Use two levels of information. A positive density of rank exceptions
requires another cycle. Testing odd ranks alone always leaves zero
upper Banach density, but the harmonic test still detects any failure
of connectivity under positive component densities.
-/
namespace Collatz

/-- A finite-time upper bound on all possible odd ranks. -/
def Unresolved (t n : Nat) : Prop := Separate t 1 n ∨ Separate t 2 n

theorem OddRank.unresolved {n : Nat} (h : OddRank n) (t : Nat) : Unresolved t n := by
  have hp : 0<n := by obtain ⟨_,hr,_⟩ := h; exact hr.start_pos
  by_cases h₁ : Separate t 1 n
  · exact .inl h₁
  · have he : steps t n = steps t (n+1) := Classical.byContradiction h₁
    exact .inr (fun g => same_component_even (same_component_of_agreement hp (by omega) he)
      (same_component_of_agreement hp (by omega) g) h)

theorem unresolved_square :
    ∃ C : Nat, ∀ H : Nat, 0<H → ∀ a : Nat,
      H*tally (Unresolved (2*(H*H))) a (2^(H*H)) ≤ C*2^(H*H) := by
  obtain ⟨C,hC⟩ := pair_square
  refine ⟨(C+1)+(C+1),fun H hH a => ?_⟩
  apply Nat.le_trans (Nat.mul_le_mul_left H (tally_either (P := Unresolved (2*(H*H)))
    (Q := Separate (2*(H*H)) 1) (R := Separate (2*(H*H)) 2) (fun _ e => e) _ _))
  rw [Nat.mul_add,Nat.add_mul,Nat.mul_comm (C+1)]
  exact Nat.add_le_add (hC H hH 1 a) (by simpa only [show Nat.sqrt 2=1 by decide +kernel] using hC H hH 2 a)

theorem odd_rank_square :
    ∃ C : Nat, ∀ H : Nat, 0<H → ∀ a : Nat, H*tally OddRank a (2^(H*H)) ≤ C*2^(H*H) := by
  obtain ⟨C,hC⟩ := unresolved_square
  refine ⟨C,fun H hH a => Nat.le_trans (Nat.mul_le_mul_left H ?_) (hC H hH a)⟩
  exact tally_subset (fun _ h => h.unresolved _) _ _

theorem exceptional_sparse_of_no_other (ho : ∀ x, ¬ OtherBasin x) :
    UniformlySparse Exceptional := by
  apply ((sparse_separation 1).union (sparse_separation 2)).subset
  intro n hn
  by_cases h : Linked n (n+1)
  · right
    intro g
    have hp := h.pos.1
    have hi := Independent.pair hp h.pos.2 (ho n) (ho (n+1)) (by omega)
    apply hn
    refine ⟨rank_component hp ?_,fun d hd => hi.rank_bound (by simp [List.cons_subset]) hd⟩
    intro y hy
    simp at hy
    rcases hy with rfl|rfl|rfl
    · exact .refl hp
    · exact h
    · exact g
  · exact .inl h

/-- Lower density is enough to distinguish the extra-cycle case
from the other two cases. -/
theorem no_other_iff_sparse (hd : ThreeBlockDensity) :
    (∀ x, ¬ OtherBasin x) ↔ UniformlySparse Exceptional :=
  ⟨exceptional_sparse_of_no_other,fun h _ hx => h.sparse (hx.exceptions hd).upper⟩

theorem rank_frequency_alternative (hd : ThreeBlockDensity) :
    UniformlySparse Exceptional ∨ LowerDensity Exceptional := by
  by_cases ho : ∀ x, ¬ OtherBasin x
  · exact .inl (exceptional_sparse_of_no_other ho)
  · obtain ⟨_,h⟩ := Classical.not_forall.mp ho
    exact .inr ((Classical.byContradiction h).exceptions hd)

end Collatz
