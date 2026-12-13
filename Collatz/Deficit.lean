import Collatz.Cliques

/-!
# Counting vertices minus distinct unordered triples

An edge is represented by its membership predicate. In the definitions
of Deficit and RankAtMost no starting index, successor or arithmetic
test on a label is used. The proof counts the faces by choosing a
unique representative for the triply indexed edge through 1.
-/
namespace Collatz

open scoped Classical

/-- One unordered triple entirely contained in s. -/
def InsideTriple (s : List Nat) (e : Nat → Prop) : Prop :=
  ∃ x y z, Triple x y z ∧ x∈s ∧ y∈s ∧ z∈s ∧ ∀ v, e v ↔ v=x ∨ v=y ∨ v=z

/-- The list es enumerates every contained triple, once each. -/
def ListsTriples (s : List Nat) (es : List (Nat → Prop)) : Prop :=
  es.Nodup ∧ ∀ e, e∈es ↔ InsideTriple s e

def VertexSet (s : List Nat) : Prop := s.Nodup ∧ ∀ x∈s, 0<x

def Deficit (s : List Nat) (d : Nat) : Prop :=
  ∃ es, ListsTriples s es ∧ s.length=es.length+d

/-- The least deficit of a finite superset of the terminals is at most d. -/
def RankAtMost (ts : List Nat) (d : Nat) : Prop :=
  ∃ s, VertexSet s ∧ ts ⊆ s ∧ ∃ j, Deficit s j ∧ j≤d

def RankIs (ts : List Nat) (d : Nat) : Prop :=
  RankAtMost ts d ∧ ∀ j, RankAtMost ts j → d≤j

theorem ListsTriples.size {s : List Nat} {es fs : List (Nat → Prop)}
    (h : ListsTriples s es) (g : ListsTriples s fs) : es.length=fs.length := by
  apply Nat.le_antisymm
  · exact h.1.length_le_of_subset (fun e he => (g.2 e).mpr ((h.2 e).mp he))
  · exact g.1.length_le_of_subset (fun e he => (h.2 e).mpr ((g.2 e).mp he))

theorem Deficit.unique {s : List Nat} {d j : Nat} (h : Deficit s d) (g : Deficit s j) : d=j := by
  obtain ⟨es,he,hl⟩ := h
  obtain ⟨fs,hf,hk⟩ := g
  have := he.size hf
  omega

theorem Triple.canonical {x y z : Nat} (h : Triple x y z) :
    ∃ n, 0<n ∧ n≠2 ∧ n≠4 ∧ ∀ v, Member n v ↔ v=x ∨ v=y ∨ v=z := by
  obtain ⟨_,_,_,n,hn,hx,hy,hz⟩ := h
  have all (v) : Member n v ↔ v=x ∨ v=y ∨ v=z := by
    unfold Member at *
    grind
  by_cases h : n=2 ∨ n=4
  · refine ⟨1,by decide,by decide,by decide,fun v => Iff.trans ?_ (all v)⟩
    rcases h with rfl|rfl <;> simp [Member,step] <;> grind
  · exact ⟨n,hn,by omega,by omega,all⟩

theorem canonical_injective {x y : Nat} (hx : 0<x) (x₂ : x≠2) (x₄ : x≠4)
    (y₂ : y≠2) (y₄ : y≠4) (he : Member x=Member y) : x=y := by
  have h : Member x y := he.symm ▸ (show Member y y from .inl rfl)
  have g : Member y x := he ▸ (show Member x x from .inl rfl)
  have aux (hr : step (step (step x))=x) : x=y := by
    have h₁ : x=1 := by have := (return_three hx).mp hr; omega
    rw [h₁] at h ⊢
    simp [Member,step] at h
    omega
  have := no_four_return hx
  have := three_uniform hx
  unfold Member at h g
  grind

/-- An index for a distinct contained triple. Use 1 for the edge
through 1, avoiding its duplicate presentations at 2 and 4. -/
def FullIndex (s : List Nat) (x : Nat) : Prop :=
  x≠2 ∧ x≠4 ∧ step x∈s ∧ step (step x)∈s

noncomputable def fullIndices (s : List Nat) : List Nat :=
  s.filter (fun x => decide (FullIndex s x))

noncomputable def losses (s : List Nat) : List Nat :=
  s.filter (fun x => !decide (FullIndex s x))

theorem mem_full {s : List Nat} {x : Nat} :
    x ∈ fullIndices s ↔ x∈s ∧ FullIndex s x := by simp [fullIndices]

theorem mem_losses {s : List Nat} {x : Nat} :
    x ∈ losses s ↔ x∈s ∧ ¬ FullIndex s x := by simp [losses]

theorem lists_canonical {s : List Nat} (hs : VertexSet s) :
    ListsTriples s ((fullIndices s).map Member) := by
  constructor
  · apply List.pairwise_map.mpr
    have hn : (fullIndices s).Nodup := hs.1.sublist List.filter_sublist
    apply List.Pairwise.imp_of_mem _ hn
    intro x y hx hy hne he
    obtain ⟨hx,x₂,x₄,_⟩ := mem_full.mp hx
    obtain ⟨_,y₂,y₄,_⟩ := mem_full.mp hy
    exact hne (canonical_injective (hs.2 x hx) x₂ x₄ y₂ y₄ he)
  · intro e
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
      obtain ⟨h,_,_,h₁,h₂⟩ := mem_full.mp hx
      exact ⟨_,_,_,triple_step (hs.2 x h),h,h₁,h₂,fun _ => Iff.rfl⟩
    · rintro ⟨x,y,z,ht,hx,hy,hz,he⟩
      obtain ⟨n,_,h₂,h₄,hm⟩ := ht.canonical
      have sub (v) (h : Member n v) : v∈s := by
        rcases (hm v).mp h with rfl|rfl|rfl <;> assumption
      refine List.mem_map.mpr ⟨n,mem_full.mpr ⟨sub _ (.inl rfl),h₂,h₄,
        sub _ (.inr (.inl rfl)),sub _ (.inr (.inr rfl))⟩,?_⟩
      exact funext fun v => propext ((hm v).trans (he v).symm)

theorem VertexSet.deficit {s : List Nat} (hs : VertexSet s) : Deficit s (losses s).length := by
  refine ⟨_,lists_canonical hs,?_⟩
  rw [List.length_map]
  have he := (List.filter_append_perm (fun x => decide (FullIndex s x)) s).length_eq
  rw [List.length_append] at he
  exact he.symm

theorem deficit_iff {s : List Nat} {d : Nat} (hs : VertexSet s) :
    Deficit s d ↔ (losses s).length=d :=
  ⟨fun h => hs.deficit.unique h,fun h => h ▸ hs.deficit⟩

theorem rank_le_iff {ts : List Nat} {d : Nat} :
    RankAtMost ts d ↔ ∃ s, VertexSet s ∧ ts ⊆ s ∧ (losses s).length≤d := by
  constructor
  · rintro ⟨s,hs,ht,j,hj,hle⟩
    exact ⟨s,hs,ht,Nat.le_trans (Nat.le_of_eq ((deficit_iff hs).mp hj)) hle⟩
  · rintro ⟨s,hs,ht,hle⟩
    exact ⟨s,hs,ht,_,hs.deficit,hle⟩

theorem RankAtMost.restrict {ts us : List Nat} {d : Nat} (h : RankAtMost ts d)
    (hsub : us ⊆ ts) : RankAtMost us d := by
  obtain ⟨s,hs,ht,hj⟩ := h
  exact ⟨s,hs,List.Subset.trans hsub ht,hj⟩

theorem RankIs.unique {ts : List Nat} {d j : Nat} (h : RankIs ts d) (g : RankIs ts j) : d=j :=
  Nat.le_antisymm (h.2 _ g.1) (g.2 _ h.1)

end Collatz
