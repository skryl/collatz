import Collatz.Deficit
import Collatz.FiniteCore

/-!
# Finite covers for the minimum deficit

A set s witnesses an upper bound if its losses fit in a list b.
This formulation allows repetitions in s and b while constructing
witnesses. RankAtMost itself always counts distinct vertices and edges.
-/
namespace Collatz

def CoveredBy (s b : List Nat) : Prop :=
  ∀ x ∈ s, 0<x ∧ (x∈b ∨ FullIndex s x)

theorem FullIndex.enlarge {s t : List Nat} {x : Nat} (h : FullIndex s x) (i : s ⊆ t) :
    FullIndex t x := ⟨h.1,h.2.1,i h.2.2.1,i h.2.2.2⟩

theorem distinct_copy (s : List Nat) :
    ∃ t : List Nat, t.Nodup ∧ s ⊆ t ∧ t ⊆ s := by
  induction s with
  | nil => exact ⟨[],by simp⟩
  | cons x s ih =>
    obtain ⟨t,hn,i,j⟩ := ih
    by_cases hx : x∈t
    · exact ⟨t,hn,List.cons_subset.mpr ⟨hx,i⟩,List.subset_cons_of_subset _ j⟩
    · exact ⟨x::t,List.nodup_cons.mpr ⟨hx,hn⟩,
        List.cons_subset.mpr ⟨by simp,List.subset_cons_of_subset _ i⟩,
        List.cons_subset.mpr ⟨by simp,List.subset_cons_of_subset _ j⟩⟩

theorem rank_cover_iff {ts : List Nat} {d : Nat} :
    RankAtMost ts d ↔ ∃ s b : List Nat, ts ⊆ s ∧ CoveredBy s b ∧ b.length≤d := by
  rw [rank_le_iff]
  constructor
  · rintro ⟨s,hs,i,hl⟩
    refine ⟨s,losses s,i,?_,hl⟩
    intro x hx
    by_cases f : FullIndex s x
    · exact ⟨hs.2 x hx,.inr f⟩
    · exact ⟨hs.2 x hx,.inl (mem_losses.mpr ⟨hx,f⟩)⟩
  · rintro ⟨s,b,i,h,hl⟩
    obtain ⟨t,hn,j,k⟩ := distinct_copy s
    refine ⟨t,⟨hn,fun _ h₁ => (h _ (k h₁)).1⟩,List.Subset.trans i j,?_⟩
    have sub : losses t ⊆ b := by
      intro x hx
      obtain ⟨hx,hf⟩ := mem_losses.mp hx
      exact (h _ (k hx)).2.resolve_right (fun e => hf (e.enlarge j))
    have hnodup : (losses t).Nodup := hn.sublist List.filter_sublist
    exact Nat.le_trans (hnodup.length_le_of_subset sub) hl

theorem CoveredBy.append {s t b c : List Nat} (h : CoveredBy s b) (g : CoveredBy t c) :
    CoveredBy (s++t) (b++c) := by
  intro x hx
  rcases List.mem_append.mp hx with hs|ht
  · obtain ⟨hp,he⟩ := h _ hs
    exact ⟨hp,he.imp (fun a => List.mem_append.mpr (.inl a))
      (fun a => a.enlarge (fun _ e => List.mem_append.mpr (.inl e)))⟩
  · obtain ⟨hp,he⟩ := g _ ht
    exact ⟨hp,he.imp (fun a => List.mem_append.mpr (.inr a))
      (fun a => a.enlarge (fun _ e => List.mem_append.mpr (.inr e)))⟩

theorem RankAtMost.append {s t : List Nat} {d e : Nat}
    (h : RankAtMost s d) (g : RankAtMost t e) : RankAtMost (s++t) (d+e) := by
  obtain ⟨s',b,i,hs,hl⟩ := rank_cover_iff.mp h
  obtain ⟨t',c,j,ht,hk⟩ := rank_cover_iff.mp g
  refine rank_cover_iff.mpr ⟨_,_,?_,hs.append ht,by rw [List.length_append]; omega⟩
  intro x hx
  exact List.mem_append.mpr ((List.mem_append.mp hx).imp (@i _) (@j _))

theorem rank_empty : RankAtMost [] 0 :=
  rank_cover_iff.mpr ⟨[],[],by simp,by simp [CoveredBy],by simp⟩

theorem rank_single {x : Nat} (hx : 0<x) : RankAtMost [x] 1 :=
  rank_cover_iff.mpr ⟨[x],[x],by simp,by simp [CoveredBy,hx],by simp⟩

/-- All vertices feeding a cycle disjoint from 1, including its
nonperiodic predecessors. -/
def OtherBasin (x : Nat) : Prop := Cyclic x ∧ ¬ Reaches x 1

theorem OtherBasin.transfer {x y : Nat} (h : OtherBasin x) (g : Linked x y) : OtherBasin y := by
  obtain ⟨⟨a,ha,hc⟩,hn⟩ := h
  exact ⟨⟨a,g.symm.trans ha,hc⟩,fun e => hn ((g.iff_of_invariant reaches_one_invariant).mpr e)⟩

private theorem closed_extension {x a : Nat} (hx : 0<x) (h : Reaches x a)
    {s : List Nat} (ha : a∈s) (hp : ∀ y∈s, 0<y) (hc : ∀ y∈s, step y∈s) :
    ∃ t : List Nat, x∈t ∧ (∀ y∈t, 0<y) ∧ (∀ y∈t, step y∈t) ∧
      ∀ y∈t, Reaches x y ∨ y∈s := by
  induction h with
  | refl => exact ⟨s,ha,hp,hc,fun _ he => .inr he⟩
  | @prev u _ _ ih =>
    obtain ⟨t,ht,hu,hg,hr⟩ := ih (step_pos hx) ha
    refine ⟨u::t,by simp,?_,?_,?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|he
      · exact hx
      · exact hu _ he
    · intro y hy
      apply List.mem_cons_of_mem
      rcases List.mem_cons.mp hy with rfl|he
      · exact ht
      · exact hg y he
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|he
      · exact .inl .refl
      · exact (hr y he).imp_left Reaches.prev

theorem OtherBasin.zero {x : Nat} (h : OtherBasin x) : RankAtMost [x] 0 := by
  obtain ⟨⟨a,ha,hc⟩,hn⟩ := h
  obtain ⟨s,hs,hp,hf,_⟩ := periodic_orbit ha.pos.2 hc
  have hr := reaches_cycle ha hc
  obtain ⟨t,ht,hu,hg,he⟩ := closed_extension ha.pos.1 hr hs (fun _ hy => (hp _ hy).1) hf
  refine rank_cover_iff.mpr ⟨t,[],List.cons_subset.mpr ⟨ht,by simp⟩,?_,by simp⟩
  intro y hy
  have hxy := (he _ hy).elim id (fun hh => hr.trans (hp _ hh).2)
  have hno : ¬ Reaches y 1 := fun e => hn (hxy.trans e)
  refine ⟨hu _ hy,.inr ⟨?_,?_,hg _ hy,hg _ (hg _ hy)⟩⟩
  · rintro rfl; exact hno (.prev .refl)
  · rintro rfl; exact hno (.prev (.prev .refl))

theorem Cyclic.anchored {x : Nat} (h : Cyclic x) : RankAtMost [2,4,x] 2 := by
  obtain ⟨a,ha,hc⟩ := h
  obtain ⟨s,hs,hp,hf,_⟩ := periodic_orbit ha.pos.2 hc
  obtain ⟨t,ht,hu,hg,_⟩ := closed_extension ha.pos.1 (reaches_cycle ha hc) hs
    (fun _ hy => (hp _ hy).1) hf
  let u := 1::2::4::t
  have closed (y) (hy : y∈u) : step y∈u := by
    simp only [u,List.mem_cons] at hy ⊢
    rcases hy with rfl|rfl|rfl|he
    · exact .inr (.inr (.inl rfl))
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inr (hg _ he)))
  refine rank_cover_iff.mpr ⟨u,[2,4],by simp [List.cons_subset,u,ht],?_,by simp⟩
  intro y hy
  constructor
  · simp only [u,List.mem_cons] at hy
    rcases hy with rfl|rfl|rfl|he <;> first | decide | exact hu _ he
  · by_cases h : y=2 ∨ y=4
    · exact .inl (by simpa)
    · exact .inr ⟨by omega,by omega,closed _ hy,closed _ (closed _ hy)⟩

end Collatz
