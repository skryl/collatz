import Collatz.Losses

/-!
# A component costs at most two

A common forward vertex a of the terminals and its successor are
enough to account for two losses. For the known component, use
2 and 4 instead. Both arguments apply to arbitrary finite sets.
-/
namespace Collatz

theorem common_target {x : Nat} (hx : 0<x) {s : List Nat} (hs : ∀ y∈s, Linked x y) :
    ∃ a, Reaches x a ∧ ∀ y∈s, Reaches y a := by
  induction s with
  | nil => exact ⟨x,.refl,by simp⟩
  | cons y s ih =>
    obtain ⟨a,hr,ha⟩ := ih (fun _ he => hs _ (List.mem_cons_of_mem _ he))
    have h := (hr.linked hx).symm.trans (hs y (by simp))
    obtain ⟨b,hb,hy⟩ := (linked_iff_meet h.pos.1 h.pos.2).mp h
    refine ⟨b,hr.trans hb,?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl|he
    · exact hy
    · exact (ha z he).trans hb

private theorem extend_path {x a : Nat} (hx : 0<x) (h : Reaches x a)
    {s b : List Nat} (hs : CoveredBy s b) (ha : a∈s) (ha' : step a∈s)
    (hb : ∀ y, Reaches y a → y=2 ∨ y=4 → y∈b) :
    ∃ t, CoveredBy t b ∧ s ⊆ t ∧ x∈t ∧ step x∈t := by
  induction h with
  | refl => exact ⟨s,hs,fun _ he => he,ha,ha'⟩
  | @prev z _ he ih =>
    obtain ⟨t,ht,hi,h₁,h₂⟩ := ih (step_pos hx) ha ha' hb
    have incl : t ⊆ z::t := List.subset_cons_of_subset _ (fun _ h => h)
    refine ⟨z::t,?_,List.Subset.trans hi incl,by simp,incl h₁⟩
    intro y hy
    rcases List.mem_cons.mp hy with e|e
    · subst y
      by_cases hz : z=2 ∨ z=4
      · exact ⟨hx,.inl (hb _ (.prev he) hz)⟩
      · exact ⟨hx,.inr ⟨by omega,by omega,incl h₁,incl h₂⟩⟩
    · exact ⟨(ht y e).1,(ht y e).2.imp_right (fun g => g.enlarge incl)⟩

private theorem extend_many {us : List Nat} {a : Nat} (hp : ∀ y∈us, 0<y)
    (hr : ∀ y∈us, Reaches y a) {b : List Nat} (hb : ∀ y, Reaches y a → y=2 ∨ y=4 → y∈b)
    {s : List Nat} (hs : CoveredBy s b) (ha : a∈s) (ha' : step a∈s) :
    ∃ t, CoveredBy t b ∧ s ⊆ t ∧ us ⊆ t := by
  induction us with
  | nil => exact ⟨s,hs,fun _ he => he,by simp⟩
  | cons u us ih =>
    obtain ⟨t,ht,hi,hj⟩ := ih (fun _ h => hp _ (List.mem_cons_of_mem _ h))
      (fun _ h => hr _ (List.mem_cons_of_mem _ h))
    obtain ⟨v,hv,hin,hu,_⟩ := extend_path (hp u (by simp)) (hr u (by simp)) ht (hi ha) (hi ha') hb
    exact ⟨v,hv,List.Subset.trans hi hin,List.cons_subset.mpr ⟨hu,List.Subset.trans hj hin⟩⟩

theorem rank_component {x : Nat} (hx : 0<x) {s : List Nat} (hs : ∀ y∈s, Linked x y) :
    RankAtMost s 2 := by
  have hp (y) (hy : y∈s) := (hs _ hy).pos.2
  obtain ⟨a,ha,hr⟩ := common_target hx hs
  by_cases he : Reaches a 1
  · have h₀ : CoveredBy [1,2,4] [2,4] := by
      intro z hz
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl|rfl|rfl <;> simp [FullIndex,step]
    obtain ⟨t,ht,_,i⟩ := extend_many hp (fun _ hy => (hr _ hy).trans he)
      (b := [2,4]) (fun _ _ e => by simpa using e) h₀ (by simp) (by decide)
    exact rank_cover_iff.mpr ⟨_,_,i,ht,by decide⟩
  · have h₁ : 0<a := (ha.linked hx).pos.2
    have h₂ : CoveredBy [a,step a] [a,step a] := by
      intro y hy
      refine ⟨?_,.inl hy⟩
      simp at hy
      rcases hy with rfl|rfl
      · exact h₁
      · exact step_pos h₁
    have hn (y) (hy : Reaches y a) (h : y=2 ∨ y=4) : y∈[a,step a] := by
      apply False.elim
      apply he
      rcases h with rfl|rfl
      · exact ((hy.linked (by decide)).iff_of_invariant reaches_one_invariant).mp (.prev .refl)
      · exact ((hy.linked (by decide)).iff_of_invariant reaches_one_invariant).mp (.prev (.prev .refl))
    obtain ⟨t,ht,_,i⟩ := extend_many hp hr hn h₂ (by simp) (by simp)
    exact rank_cover_iff.mpr ⟨_,_,i,ht,by simp⟩

theorem rank_other {x : Nat} (hx : OtherBasin x) {s : List Nat} (hs : ∀ y∈s, Linked x y) :
    RankAtMost s 0 := by
  induction s with
  | nil => exact rank_empty
  | cons y s ih =>
    exact (hx.transfer (hs y (by simp))).zero.append
      (ih (fun _ h => hs _ (List.mem_cons_of_mem _ h)))

/-- Once 2 and 4 are required, adding 1 costs nothing. -/
theorem rank_anchor_iff {s : List Nat} {d : Nat} :
    RankAtMost (1::2::4::s) d ↔ RankAtMost (2::4::s) d := by
  constructor
  · intro h
    exact h.restrict (List.subset_cons_of_subset _ (fun _ he => he))
  · intro h
    obtain ⟨t,b,i,hc,hl⟩ := rank_cover_iff.mp h
    have inc : t ⊆ 1::t := List.subset_cons_of_subset _ (fun _ e => e)
    refine rank_cover_iff.mpr ⟨1::t,b,List.cons_subset.mpr
      ⟨by simp,List.Subset.trans i inc⟩,?_,hl⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|he
    · exact ⟨by decide,.inr ⟨by decide,by decide,inc (i (by simp [step])),
        inc (i (by simp [step]))⟩⟩
    · exact ⟨(hc _ he).1,(hc _ he).2.imp_right (fun g => g.enlarge inc)⟩

theorem rank_triangle_iff {s : List Nat} {d : Nat} :
    RankIs (1::2::4::s) d ↔ RankIs (2::4::s) d := by
  simp only [RankIs,rank_anchor_iff]

end Collatz
