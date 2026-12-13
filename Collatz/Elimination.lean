import Collatz.Cliques
import Collatz.ForwardEnds

/-!
# Detecting extra cycles by finite vertex elimination

At a removable vertex all neighbors in the finite test set fit in a
single incident triple. The triple may use vertices outside the test
set. The test quantifies over all finite sets, with adjacency taken
in the entire hypergraph.
-/
namespace Collatz

def Removable (s : List Nat) (x : Nat) : Prop :=
  ∃ y z, Triple x y z ∧ ∀ u ∈ s, Together x u → u=y ∨ u=z

def Peelable : Prop :=
  ∀ s : List Nat, s≠[] → (∀ x ∈ s, 0<x) → ∃ x ∈ s, Removable s x

def TwoDegenerate : Prop :=
  ∀ s : List Nat, s≠[] → (∀ x ∈ s, 0<x) →
    ∃ x ∈ s, ∃ y z, ∀ u ∈ s, Together x u → u=y ∨ u=z

theorem Peelable.degenerate (h : Peelable) : TwoDegenerate := by
  intro s hne hs
  obtain ⟨x,hx,y,z,_,hg⟩ := h s hne hs
  exact ⟨x,hx,y,z,hg⟩

theorem finite_source {s : List Nat} (h : ∃ x ∈ s, ¬ Reaches (step x) x) :
    ∃ x ∈ s, ∀ y ∈ s, ¬ Reaches (step y) x := by
  induction s with
  | nil => simp at h
  | cons a s ih =>
    by_cases he : ∃ y ∈ s, ¬ Reaches (step y) y
    · obtain ⟨x,hx,hm⟩ := ih he
      by_cases ha : Reaches (step a) x
      · refine ⟨a,by simp,?_⟩
        intro y hy hg
        have h' := hg.trans (.prev ha)
        rcases List.mem_cons.mp hy with rfl|hy
        · exact hm x hx (periodic_downstream hg (.prev ha))
        · exact hm y hy h'
      · refine ⟨x,List.mem_cons_of_mem _ hx,?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl|hy
        · exact ha
        · exact hm y hy
    · obtain ⟨y,hy,hh⟩ := h
      rcases List.mem_cons.mp hy with rfl|hy
      · refine ⟨y,by simp,?_⟩
        intro z hz hg
        rcases List.mem_cons.mp hz with rfl|hz
        · exact hh hg
        · exact he ⟨z,hz,fun hc => hh (periodic_downstream hc (.prev hg))⟩
      · exact False.elim (he ⟨y,hy,hh⟩)

theorem from_one {x : Nat} (h : Reaches 1 x) : x=1 ∨ x=2 ∨ x=4 := by
  obtain ⟨j,rfl⟩ := h.atTime
  clear h
  induction j with
  | zero => exact .inl rfl
  | succ j ih =>
    rw [steps]
    rcases ih with e|e|e <;> rw [e] <;> decide

theorem peelable_of_cycles (h : ∀ x, 0<x → Reaches (step x) x → Reaches x 1) : Peelable := by
  intro s hne hp
  by_cases he : ∃ x ∈ s, ¬ Reaches (step x) x
  · obtain ⟨x,hx,hm⟩ := finite_source he
    refine ⟨x,hx,_,_,triple_step (hp x hx),?_⟩
    intro y hy ht
    rcases ht.arc with e|e|e|e
    · exact .inl e.symm
    · exact False.elim (hm y hy (e.symm ▸ Reaches.refl))
    · exact .inr e.symm
    · exact False.elim (hm y hy (.prev (by rw [e]; exact .refl)))
  · have known y (hy : y ∈ s) : y=1 ∨ y=2 ∨ y=4 := by
      have hc : Reaches (step y) y := Classical.byContradiction fun e => he ⟨y,hy,e⟩
      exact from_one (periodic_return hc (h y (hp _ hy) hc))
    obtain ⟨x,hx⟩ : ∃ x, x∈s := by
      cases s with
      | nil => contradiction
      | cons a s => exact ⟨a,by simp⟩
    refine ⟨x,hx,_,_,triple_step (hp x hx),?_⟩
    intro y hy ht
    have hk := known y hy
    have hn := ht.ne
    rcases known x hx with rfl|rfl|rfl <;> simp [step] <;> omega

theorem periodic_orbit {x : Nat} (hx : 0<x) (hc : Reaches (step x) x) :
    ∃ s : List Nat, x∈s ∧ (∀ a ∈ s, 0<a ∧ Reaches x a) ∧
      (∀ a ∈ s, step a ∈ s) ∧ ∀ a ∈ s, ∃ b∈s, step b=a := by
  obtain ⟨p,hp⟩ := hc.atTime
  have he : steps (p+1) x=x := by rw [Nat.add_comm,steps_add]; exact hp
  let s := (List.range (p+1)).map (fun i => steps i x)
  have mem i hi : steps i x∈s :=
    List.mem_map.mpr ⟨i,List.mem_range.mpr (show i<p+1 from hi),rfl⟩
  have root : x∈s := mem 0 (by omega)
  refine ⟨s,root,?_,?_,?_⟩
  · intro a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    exact ⟨((steps_reach i x).linked hx).pos.2,steps_reach i x⟩
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    have := List.mem_range.mp hi
    change steps (i+1) x∈s
    by_cases h : i=p
    · rw [h,he]
      exact root
    · exact mem _ (by omega)
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    have := List.mem_range.mp hi
    cases i with
    | zero => exact ⟨_,mem p (by omega),he⟩
    | succ i => exact ⟨_,mem i (by omega),rfl⟩

theorem TwoDegenerate.cycles (h : TwoDegenerate) (x : Nat) (hx : 0<x)
    (hc : Reaches (step x) x) : Reaches x 1 := by
  obtain ⟨s,hne,hp,hf,hb⟩ := periodic_orbit hx hc
  obtain ⟨a,ha,y,z,hm⟩ := h s (List.ne_nil_of_mem hne) (fun _ he => (hp _ he).1)
  obtain ⟨b,hb,e⟩ := hb a ha
  obtain ⟨hu,hr⟩ := hp a ha
  have h₁ := hm _ (hf a ha) (neighbor_step hu).together
  have h₂ := hm _ (hf _ (hf a ha)) ⟨_,(triple_step hu).rotate.rotate.swap⟩
  have h₃ := hm _ hb (by rw [← e]; exact (neighbor_step (hp b hb).1).together.symm)
  have h₄ := (three_uniform hu).2.2
  have h₅ : b≠step a := by
    intro eq
    rw [eq] at e
    exact (three_uniform hu).2.1 e.symm
  have eq : b=step (step a) := by grind
  rw [eq] at e
  apply hr.trans
  rcases (return_three hu).mp e with rfl|rfl|rfl
  · exact .refl
  · exact .prev .refl
  · exact .prev (.prev .refl)

theorem peelable_iff_cycles :
    Peelable ↔ ∀ x, 0<x → Reaches (step x) x → Reaches x 1 :=
  ⟨fun h => h.degenerate.cycles,peelable_of_cycles⟩

theorem peelable_iff_degenerate : Peelable ↔ TwoDegenerate :=
  ⟨Peelable.degenerate,fun h => peelable_of_cycles h.cycles⟩

/-- Both conditions on the right use only incidence, equality and the
positive vertex domain. The first excludes escape, the second extra cycles. -/
theorem conjecture_iff_elimination :
    Conjecture ↔ (∀ x, 0<x → IsolatedType x) ∧ Peelable := by
  rw [peelable_iff_cycles,conjecture_iff_isolation]

end Collatz
