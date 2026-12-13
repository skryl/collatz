import Collatz.Connectivity

/-! Hyperedges are indexed by their starting vertices. Different indices
can label the same unordered triple on the cycle through 1. -/

namespace Collatz

/-- Every hyperedge really has three different vertices. -/
theorem three_uniform {n : Nat} (hn : 0 < n) :
    n ≠ step n ∧ n ≠ step (step n) ∧ step n ≠ step (step n) := by
  unfold step
  split <;> split <;> omega

/-- Consecutive triples coincide exactly on the known three-cycle. -/
theorem consecutive_equal {n : Nat} (hn : 0 < n) :
    (∀ v, Member n v ↔ Member (step n) v) ↔ n = 1 ∨ n = 2 ∨ n = 4 := by
  have hc : step (step (step n)) = n ↔ n = 1 ∨ n = 2 ∨ n = 4 := by
    unfold step
    split <;> split <;> split <;> omega
  rw [← hc]
  constructor
  · intro h
    have hmem := (h n).mp (.inl rfl)
    obtain ⟨h1, h2, _⟩ := three_uniform hn
    exact ((hmem.resolve_left h1).resolve_left h2).symm
  · intro h v
    unfold Member
    rw [h]
    grind

/-- A chain in which consecutive triples share at least two distinct vertices. -/
inductive Chain : Nat → Nat → Prop where
  | overlap {a b u v : Nat} (ha : 0 < a) (hb : 0 < b) (hne : u ≠ v)
      (au : Member a u) (av : Member a v) (bu : Member b u) (bv : Member b v) : Chain a b
  | trans {a b c : Nat} (hab : Chain a b) (hbc : Chain b c) : Chain a c

theorem Chain.symm {a b : Nat} (h : Chain a b) : Chain b a := by
  induction h with
  | overlap ha hb hne au av bu bv => exact .overlap hb ha hne bu bv au av
  | trans _ _ ih jh => exact jh.trans ih

theorem chain_step {a : Nat} (ha : 0 < a) : Chain a (step a) :=
  .overlap ha (step_pos ha) (three_uniform ha).2.2
    (.inr (.inl rfl)) (.inr (.inr rfl)) (.inl rfl) (.inr (.inl rfl))

theorem Member.chain {n a : Nat} (h : Member n a) (hn : 0 < n) : Chain n a := by
  rcases h with rfl | rfl | rfl
  · exact (chain_step hn).trans (chain_step hn).symm
  · exact chain_step hn
  · exact (chain_step hn).trans (chain_step (step_pos hn))

/-- Ordinary vertex connectivity and two-vertex overlap give exactly
the same partition, with no assumption about the conjecture. -/
theorem chain_iff_linked {a b : Nat} : Chain a b ↔ Linked a b := by
  constructor
  · intro h
    induction h with
    | overlap ha hb _ au _ bu _ =>
      exact (Linked.edge ha (.inl rfl) au).trans (.edge hb bu (.inl rfl))
    | trans _ _ ih jh => exact ih.trans jh
  · intro h
    induction h with
    | refl ha => exact (chain_step ha).trans (chain_step ha).symm
    | edge hn hx hy => exact (hx.chain hn).symm.trans (hy.chain hn)
    | trans _ _ ih jh => exact ih.trans jh

theorem chains_iff_conjecture :
    (∀ a b : Nat, 0 < a → 0 < b → Chain a b) ↔ Conjecture := by
  simp only [chain_iff_linked]
  exact connected_iff_conjecture

end Collatz
