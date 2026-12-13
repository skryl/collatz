import Collatz.Splitting
import Collatz.Isolation

/-!
# Which end, if any, points forward?

A forward end has regions closed under the decoded ordinary arrow.
All other ends have a unique first entry into the deleted set at
every sufficiently large cutoff.
-/
namespace Collatz

theorem Stays.weaken {N M x : Nat} (h : Stays N x) (hle : M≤N) : Stays M x :=
  fun y hy => Nat.lt_of_le_of_lt hle (h y hy)

theorem Reaches.next {x y : Nat} (h : Reaches x y) : Reaches (step x) (step y) := by
  obtain ⟨j,rfl⟩ := h.atTime
  exact Reaches.of_eq (step_steps j x)

theorem periodic_downstream {x y : Nat} (hc : Reaches (step x) x) (h : Reaches x y) :
    Reaches (step y) y := ((periodic_return hc h).next.trans hc).trans h

/-- The extra piece is present precisely until a cycle vertex in this
component is removed. For a component without a cycle it is permanent. -/
theorem avoiding_iff {x N : Nat} (hx : 0<x) :
    (∃ y, Linked x y ∧ Stays N y) ↔
    ¬ ∃ a, a≤N ∧ Linked x a ∧ Reaches (step a) a := by
  constructor
  · rintro ⟨y,hy,hs⟩ ⟨a,ha,hx',hc⟩
    exact Nat.not_lt_of_ge ha (hs a (reaches_cycle (hy.symm.trans hx') hc))
  · intro hn
    by_cases h : Cyclic x
    · obtain ⟨a,hxa,hc⟩ := h
      refine ⟨a,hxa,?_⟩
      intro y hy
      exact Nat.lt_of_not_ge fun he => hn ⟨y,he,hxa.trans (hy.linked hxa.pos.2),
        periodic_downstream hc hy⟩
    · exact (escapes_iff_avoiding hx).mp (no_repeat_iff_escapes.mp
        ((no_repeat_iff_acyclic hx).mpr h)) N

/-- Every chosen piece is closed under following the arrow. -/
def GraphEnd.Forward {x : Nat} (E : GraphEnd x) : Prop :=
  ∀ N y, E.region N y → E.region N (step y)

theorem GraphEnd.Forward.stays {x N y : Nat} {E : GraphEnd x}
    (h : E.Forward) (hy : E.region N y) : Stays N y := by
  intro a ha
  induction ha with
  | refl => exact GraphEnd.above hy
  | prev _ ih => exact ih (h _ _ hy)

theorem GraphEnd.Forward.nonisolated {x : Nat} {E : GraphEnd x} (h : E.Forward) :
    ¬ E.Isolated := by
  apply (all_rich_iff E).mp
  intro N
  obtain ⟨y,hy⟩ := E.choose_level N
  obtain ⟨a,ha,hu⟩ := (h.stays hy).rich
  exact ⟨a,GraphEnd.move hy ha,hu⟩

theorem forward_unique {x : Nat} {E F : GraphEnd x} (h : E.Forward) (g : F.Forward) :
    E=F := by
  apply ends_equal
  intro N
  obtain ⟨a,ha⟩ := E.choose_level N
  obtain ⟨b,hb⟩ := F.choose_level N
  have he := stays_connected (h.stays ha) (g.stays hb)
    ((GraphEnd.link ha).symm.trans (GraphEnd.link hb))
  exact ⟨b,GraphEnd.move ha he,hb⟩

def escapingEnd {x : Nat} (hx : 0<x) (h : Escapes x) : GraphEnd x where
  region N y := Linked x y ∧ Stays N y
  level N := by
    obtain ⟨a,ha,hs⟩ := (escapes_iff_avoiding hx).mp h N
    exact ⟨a,hs.above,fun y => ⟨fun hy => stays_connected hs hy.2 (ha.symm.trans hy.1),
      fun hy => ⟨ha.trans hy.linked,hs.transfer hy⟩⟩⟩
  nested := fun hle g => ⟨g.1,g.2.weaken hle⟩
  base := ⟨.refl hx,fun _ hy => (hy.linked hx).pos.2⟩

theorem escapes_iff_forward {x : Nat} (hx : 0<x) :
    Escapes x ↔ ∃ E : GraphEnd x, E.Forward := by
  constructor
  · intro h
    refine ⟨escapingEnd hx h,?_⟩
    rintro N y ⟨hy,hs⟩
    exact ⟨hy.trans (linked_step hy.pos.2),fun _ g => hs _ (.prev g)⟩
  · rintro ⟨E,h⟩
    apply (escapes_iff_avoiding hx).mpr
    intro N
    obtain ⟨y,hy⟩ := E.choose_level N
    exact ⟨y,GraphEnd.link hy,h.stays hy⟩

theorem inward_iff {x : Nat} (E : GraphEnd x) :
    ¬ E.Forward ↔ ∃ K, ∀ N, K≤N → ∃ a, Gate N a ∧ E.region N (2*a) ∧
      ∀ b, Gate N b → E.region N (2*b) → a=b := by
  constructor
  · intro hn
    obtain ⟨K,hK⟩ := Classical.not_forall.mp hn
    obtain ⟨y,hy⟩ := Classical.not_forall.mp hK
    have hmem : E.region K y := Classical.byContradiction fun hh =>
      hy fun h => False.elim (hh h)
    have hsy : step y ≤ K := Nat.le_of_not_gt fun h =>
      hy fun _ => GraphEnd.move hmem (tail_step (GraphEnd.above hmem) h)
    refine ⟨K,?_⟩
    intro N hN
    obtain ⟨z,hz⟩ := E.choose_level N
    have hnz : ¬ Stays N z := by
      intro h
      have hs := (h.weaken hN).transfer (GraphEnd.connected (E.nested hN hz) hmem)
      exact Nat.not_lt_of_ge hsy (hs _ (.prev .refl))
    obtain ⟨a,ha⟩ := Classical.byContradiction fun e => hnz (stays_iff.mpr e)
    obtain ⟨ga,hg⟩ := (exit_iff_gate (GraphEnd.above hz)).mp ha
    have ea := GraphEnd.move hz hg
    exact ⟨a,ga,ea,fun b gb eb => (gate_components ga gb).mp (GraphEnd.connected ea eb)⟩
  · rintro ⟨K,H⟩ hf
    obtain ⟨a,ga,ha,_⟩ := H K (Nat.le_refl _)
    exact stays_iff.mp (hf.stays ha) ⟨a,ga.exit⟩

theorem conjecture_iff_inward :
    Conjecture ↔ (∀ x, 0<x → ∀ E : GraphEnd x, ¬ E.Forward) ∧
      (∀ a, 0<a → Reaches (step a) a → Reaches a 1) := by
  rw [conjecture_iff_isolation]
  apply and_congr_left'
  constructor
  · intro h x hx E hE
    exact (nonisolated_iff_escapes hx).mpr
      ((escapes_iff_forward hx).mpr ⟨E,hE⟩) (h x hx)
  · intro h x hx
    apply Classical.byContradiction
    intro hi
    obtain ⟨E,he⟩ := (escapes_iff_forward hx).mp ((nonisolated_iff_escapes hx).mp hi)
    exact h x hx E he

end Collatz
