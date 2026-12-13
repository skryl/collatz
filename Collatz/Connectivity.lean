import Collatz.Basic

/-!
# What an undirected component remembers

Two vertices lie in the same component precisely when their forward paths share
a vertex. The paths may take different numbers of steps to get there. This gives
a way to translate between dynamical statements and cuts of the hypergraph.
-/

namespace Collatz

/-- The reflexive transitive closure of the directed Collatz step. -/
inductive Reaches : Nat → Nat → Prop where
  | refl {x : Nat} : Reaches x x
  | prev {x y : Nat} (h : Reaches (step x) y) : Reaches x y

theorem Reaches.trans {x y z : Nat} (hxy : Reaches x y) (hyz : Reaches y z) :
    Reaches x z := by
  induction hxy with
  | refl => exact hyz
  | prev _ ih => exact .prev (ih hyz)

theorem Reaches.linked {x y : Nat} (h : Reaches x y) (hx : 0 < x) : Linked x y := by
  induction h with
  | refl => exact .refl hx
  | prev _ ih => exact (linked_step hx).trans (ih (step_pos hx))

/-- Forward paths from these vertices have a common vertex. -/
def Meet (x y : Nat) : Prop := ∃ z, Reaches x z ∧ Reaches y z

/-- If the common vertex is y itself, use its successor for the shifted path. -/
theorem meet_invariant (x : Nat) : Invariant (Meet x) := by
  intro y _
  constructor
  · rintro ⟨z, hx, hy⟩
    cases hy with
    | refl => exact ⟨_, hx.trans (.prev .refl), .refl⟩
    | prev h => exact ⟨_, hx, h⟩
  · rintro ⟨z, hx, hy⟩
    exact ⟨z, hx, .prev hy⟩

theorem linked_iff_meet {x y : Nat} (hx : 0 < x) (hy : 0 < y) :
    Linked x y ↔ Meet x y := by
  constructor
  · intro h
    exact (h.iff_of_invariant (meet_invariant x)).mp ⟨x, .refl, .refl⟩
  · rintro ⟨_, h₁, h₂⟩
    exact (h₁.linked hx).trans (h₂.linked hy).symm

/-- A component defines a predicate constant on every hyperedge. -/
theorem component_invariant (x : Nat) : Invariant (Linked x) := by
  intro y hy
  exact ⟨fun h => h.trans (linked_step hy), fun h => h.trans (linked_step hy).symm⟩

/-- No hyperedge-closed subset separates two positive vertices. -/
def NoProperCut : Prop :=
  ∀ P : Nat → Prop, Invariant P → ∀ x y, 0 < x → 0 < y → (P x ↔ P y)

theorem connected_iff_noProperCut : Connected ↔ NoProperCut := by
  constructor
  · intro h P hP x y hx hy
    exact (h x y hx hy).iff_of_invariant hP
  · intro h x y hx hy
    exact (h (Linked x) (component_invariant x) x y hx hy).mp (.refl hx)

/-- The sole arithmetic input here is that 1 returns to itself in three steps. -/
theorem reaches_one_invariant : Invariant (fun x => Reaches x 1) := by
  intro n _
  constructor
  · intro h
    cases h with
    | refl => exact .prev (.prev .refl)
    | prev k => exact k
  · exact Reaches.prev

theorem linked_one_iff {n : Nat} (hn : 0 < n) : Linked n 1 ↔ Reaches n 1 :=
  ⟨fun h => (h.iff_of_invariant reaches_one_invariant).mpr .refl, fun h => h.linked hn⟩

/-- Every positive starting value reaches 1 after finitely many ordinary steps. -/
def Conjecture : Prop := ∀ n, 0 < n → Reaches n 1

theorem connected_iff_conjecture : Connected ↔ Conjecture := by
  constructor
  · intro h n hn
    exact (linked_one_iff hn).mp (h n 1 hn (by decide))
  · intro h x y hx hy
    exact (linked_iff_meet hx hy).mpr ⟨1, h x hx, h y hy⟩

end Collatz
