import Collatz.Overlap
import Collatz.Affine

/-!
# Recovering one-step neighbors from bare triples

Triple forgets the starting index and the order of all three vertices.
Repeated copies of the same triple count just once. All the tests in the
decoder below use only this incidence relation and equality of vertices.
-/

namespace Collatz

/-- The simple, unordered three-uniform hypergraph. -/
def Triple (x y z : Nat) : Prop :=
  x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ ∃ n, 0 < n ∧ Member n x ∧ Member n y ∧ Member n z

def Together (x y : Nat) : Prop := ∃ z, Triple x y z

/-- Two different third vertices witness two different unordered edges. -/
def Shared (x y : Nat) : Prop := ∃ z w, z ≠ w ∧ Triple x y z ∧ Triple x y w

def Bare (x : Nat) : Prop := ∀ y, ¬ Shared x y

/-- Incidence-only test for being one ordinary step apart. -/
def Neighbor (x y : Nat) : Prop :=
  Shared x y ∨ (Together x y ∧ (Bare x ∨ Bare y))

theorem Triple.swap {x y z : Nat} (h : Triple x y z) : Triple y x z := by
  obtain ⟨h₁,h₂,h₃,n,hn,hx,hy,hz⟩ := h
  exact ⟨Ne.symm h₁,h₃,h₂,n,hn,hy,hx,hz⟩

theorem Triple.rotate {x y z : Nat} (h : Triple x y z) : Triple y z x := by
  obtain ⟨h₁,h₂,h₃,n,hn,hx,hy,hz⟩ := h
  exact ⟨h₃,Ne.symm h₁,Ne.symm h₂,n,hn,hy,hz,hx⟩

theorem triple_step {x : Nat} (hx : 0 < x) : Triple x (step x) (step (step x)) := by
  obtain ⟨h₁,h₂,h₃⟩ := three_uniform hx
  exact ⟨h₁,h₂,h₃,x,hx,.inl rfl,.inr (.inl rfl),.inr (.inr rfl)⟩

theorem Together.symm {x y : Nat} (h : Together x y) : Together y x := by
  obtain ⟨z,hz⟩ := h
  exact ⟨z,hz.swap⟩

theorem Shared.symm {x y : Nat} (h : Shared x y) : Shared y x := by
  obtain ⟨z,w,hne,hz,hw⟩ := h
  exact ⟨z,w,hne,hz.swap,hw.swap⟩

theorem Neighbor.symm {x y : Nat} (h : Neighbor x y) : Neighbor y x := by
  rcases h with h | ⟨h,hb⟩
  · exact .inl h.symm
  · exact .inr ⟨h.symm,hb.symm⟩

theorem Neighbor.together {x y : Nat} (h : Neighbor x y) : Together x y := by
  rcases h with ⟨z,_,_,hz,_⟩ | ⟨h,_⟩
  · exact ⟨z,hz⟩
  · exact h

theorem Together.pos {x y : Nat} (h : Together x y) : 0 < x ∧ 0 < y := by
  obtain ⟨_,_,_,_,_,hn,hx,hy,_⟩ := h
  exact ⟨hx.pos hn,hy.pos hn⟩

private theorem arc {n x y : Nat} (hx : Member n x) (hy : Member n y) (hne : x ≠ y) :
    step x = y ∨ step y = x ∨
    (x=n ∧ y=step (step n)) ∨ (y=n ∧ x=step (step n)) := by
  unfold Member at *
  grind

theorem Together.arc {x y : Nat} (h : Together x y) :
    step x=y ∨ step y=x ∨ step (step x)=y ∨ step (step y)=x := by
  obtain ⟨_,hne,_,_,_,_,hx,hy,_⟩ := h
  have := Collatz.arc hx hy hne
  grind

theorem no_four_return {x : Nat} (hx : 0 < x) : step (step (step (step x))) ≠ x := by
  unfold step
  repeat' first | split | omega

/-- A nonadjacent pair can occur only as the two ends of a triple.
Two distinct such triples would produce a four-step return. -/
theorem Shared.adjacent {x y : Nat} (h : Shared x y) : step x = y ∨ step y = x := by
  obtain ⟨z,w,hne,⟨hxy,hxz,hyz,n,hn,hx,hy,hz⟩,_,hxw,hyw,m,_,hx',hy',hw⟩ := h
  have diff : n ≠ m := by
    intro he
    subst m
    unfold Member at *
    grind
  have no := no_four_return (hx.pos hn)
  have := arc hx hy hxy
  have := arc hx' hy' hxy
  grind

private theorem shared_step {x : Nat} (hx : 2 < x) : Shared x (step x) := by
  have h₁ := triple_step (x := x) (by omega)
  have h₂ := (triple_step (x := 2*x) (by omega)).rotate
  rw [step_double] at h₂
  refine ⟨_,_,?_,h₁,h₂⟩
  unfold step
  split <;> split <;> omega

private theorem at_one {n : Nat} (h : Member n 1) {v : Nat} (hv : Member n v) :
    v=1 ∨ v=2 ∨ v=4 := by
  have : n=1 ∨ n=2 ∨ n=4 := by
    unfold Member step at h
    split at h <;> split at h <;> omega
  rcases this with rfl | rfl | rfl <;>
    unfold Member step at hv <;> simp at hv <;> omega

theorem bare_one : Bare 1 := by
  rintro y ⟨z,w,hne,⟨h₁,h₂,h₃,_,_,hx,hy,hz⟩,_,h₄,h₅,_,_,hx',_,hw⟩
  have := at_one hx hy
  have := at_one hx hz
  have := at_one hx' hw
  omega

theorem bare_iff {x : Nat} (hx : 0 < x) : Bare x ↔ x=1 := by
  constructor
  · intro h
    by_cases he : x=2
    · subst x
      exact False.elim (h 4 (shared_step (x := 4) (by decide)).symm)
    by_cases hl : 2 < x
    · exact False.elim (h _ (shared_step hl))
    omega
  · rintro rfl; exact bare_one

private theorem bare_adjacent {x y : Nat} (h : Together x y) (hb : Bare x) :
    step x=y ∨ step y=x := by
  obtain rfl := (bare_iff h.pos.1).mp hb
  obtain ⟨_,hne,_,_,_,_,hx,hy,_⟩ := h
  rcases at_one hx hy with rfl | rfl | rfl
  · exact False.elim (hne rfl)
  · exact .inr rfl
  · exact .inl rfl

theorem neighbor_step {x : Nat} (hx : 0 < x) : Neighbor x (step x) := by
  by_cases hl : 2 < x
  · exact .inl (shared_step hl)
  refine .inr ⟨⟨_,triple_step hx⟩,?_⟩
  rcases (show x=1 ∨ x=2 by omega) with rfl | rfl
  · exact .inl bare_one
  · exact .inr bare_one

/-- The reconstructed relation is precisely undirected adjacency,
without using numerical labels in its definition. -/
theorem neighbor_iff {x y : Nat} :
    Neighbor x y ↔ 0 < x ∧ 0 < y ∧ (step x=y ∨ step y=x) := by
  constructor
  · intro h
    refine ⟨h.together.pos.1,h.together.pos.2,?_⟩
    rcases h with h | ⟨h,hb|hb⟩
    · exact h.adjacent
    · exact bare_adjacent h hb
    · exact (bare_adjacent h.symm hb).symm
  · rintro ⟨hx,hy,h|h⟩
    · rw [← h]; exact neighbor_step hx
    · rw [← h]; exact (neighbor_step hy).symm

end Collatz
