import Collatz.Distribution

/-!
# Counting disjoint consecutive blocks

A packed set supplies a positive fraction of anchors in every large
relative window. Even after including the last member of each block,
the chosen intervals are disjoint and contained in the window.
-/
namespace Collatz

def Packed (L m r d : Nat) (P : Nat → Prop) : Prop :=
  ∃ D, 0 < D ∧ ∀ X, D ≤ X → ∃ us : List Nat, us.Nodup ∧ X ≤ D*us.length ∧
    (∀ u ∈ us, ∀ v ∈ us, u < v → u+L < v) ∧
    ∀ u ∈ us, X<u ∧ d*(u+L) ≤ (d+1)*X ∧ (∃ k, u=r+m*k) ∧ P u

theorem Packed.of_indices {L m r d : Nat} {P : Nat → Prop} (hm : 0<m)
    (h : ∃ D, 0 < D ∧ ∀ X, D ≤ X → ∃ ks : List Nat, ks.Nodup ∧ X ≤ D*ks.length ∧
      ∀ k ∈ ks, BlockWindow L (m*(L+1)) r d X k ∧ P (r+m*(L+1)*k)) :
    Packed L m r d P := by
  obtain ⟨D,hD,H⟩ := h
  let a := m*(L+1)
  have ha : 0<a := Nat.mul_pos hm (by omega)
  have hl : L+1 ≤ a := Nat.le_mul_of_pos_left _ hm
  refine ⟨D,hD,?_⟩
  intro X hX
  obtain ⟨ks,hn,hcount,hks⟩ := H X hX
  refine ⟨ks.map (fun k => r+a*k),map_distinct hn ?_,by rw [List.length_map]; exact hcount,?_,?_⟩
  · intro i _ j _ he
    exact Nat.eq_of_mul_eq_mul_left ha (Nat.add_left_cancel he)
  · intro u hu v hv hlt
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hv
    have hij := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_left hlt)
    have he := Nat.mul_le_mul_left a hij
    rw [Nat.mul_succ] at he
    omega
  · intro u hu
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hu
    obtain ⟨hw,hp⟩ := hks k hk
    exact ⟨hw.1,hw.2,⟨(L+1)*k,by unfold a; rw [Nat.mul_assoc]⟩,hp⟩

theorem Packed.mono {L m r d : Nat} {P Q : Nat → Prop} (h : Packed L m r d P)
    (imp : ∀ u, P u → Q u) : Packed L m r d Q := by
  obtain ⟨D,hD,H⟩ := h
  refine ⟨D,hD,?_⟩
  intro X hX
  obtain ⟨us,hn,hl,hsep,hu⟩ := H X hX
  refine ⟨us,hn,hl,hsep,?_⟩
  intro u hmem
  obtain ⟨h₁,h₂,h₃,hp⟩ := hu u hmem
  exact ⟨h₁,h₂,h₃,imp u hp⟩

/-- Use a finer stride to impose an eventual property at the anchors. -/
theorem Packed.filter_stride {L m r d p : Nat} {P Q : Nat → Prop}
    (h : Packed L (m*p) r d P) (M : Nat)
    (imp : ∀ k, M ≤ r+m*p*k → P (r+m*p*k) → Q (r+m*p*k)) : Packed L m r d Q := by
  obtain ⟨D,hD,H⟩ := h
  refine ⟨D+M,by omega,?_⟩
  intro X hX
  obtain ⟨us,hn,hl,hsep,hu⟩ := H X (by omega)
  refine ⟨us,hn,Nat.le_trans hl (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)),hsep,?_⟩
  intro u hmem
  obtain ⟨h₁,h₂,⟨k,rfl⟩,hp⟩ := hu u hmem
  exact ⟨h₁,h₂,⟨p*k,by rw [Nat.mul_assoc]⟩,imp k (by omega) hp⟩

theorem Packed.lower {L m r d : Nat} {P : Nat → Prop} (h : Packed L m r d P)
    (hd : 0 < d) : LowerDensity P := by
  obtain ⟨D,hD,H⟩ := h
  refine Annular.lower ⟨(d+1)*D,Nat.mul_pos (by omega) hD,?_⟩
  intro n hn
  obtain ⟨us,hu,hl,_,hus⟩ := H (D*n) (Nat.le_mul_of_pos_right _ hn)
  refine ⟨us,hu,Nat.le_of_mul_le_mul_left hl hD,?_⟩
  intro u hmem
  obtain ⟨h₁,h₂,_,hp⟩ := hus u hmem
  have := Nat.le_mul_of_pos_left n hD
  rw [Nat.mul_assoc]
  exact ⟨by omega,Nat.le_trans (Nat.le_add_right _ L)
    (Nat.le_trans (Nat.le_mul_of_pos_left _ hd) h₂),hp⟩

end Collatz
