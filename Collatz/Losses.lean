import Collatz.RankTools

/-!
# The two deficit tests at a vertex

The minimum for the vertex alone detects a component feeding another
cycle. Requiring the set to contain the known triangle as well detects
escape. The minima are taken over all finite vertex sets.
-/
namespace Collatz

theorem Cyclic.transfer {x y : Nat} (h : Cyclic x) (g : Linked x y) : Cyclic y := by
  obtain ⟨a,ha,hc⟩ := h
  exact ⟨a,g.symm.trans ha,hc⟩

theorem rank_trivial {s : List Nat} (hp : ∀ x∈s, 0<x) : RankAtMost s s.length :=
  rank_cover_iff.mpr ⟨s,s,fun _ h => h,fun x h => ⟨hp x h,.inl h⟩,Nat.le_refl _⟩

theorem two_lost {s : List Nat} (h : 2∈s) : 2∈losses s :=
  mem_losses.mpr ⟨h,fun g => g.1 rfl⟩

theorem four_lost {s : List Nat} (h : 4∈s) : 4∈losses s :=
  mem_losses.mpr ⟨h,fun g => g.2.1 rfl⟩

private theorem next_loss {s : List Nat} {u : Nat} (hp : 0<u)
    (h : ¬ FullIndex s u) (ht : step u∈s) :
    ∃ v∈losses s, u≠v ∧ Linked u v := by
  by_cases hf : FullIndex s (step u)
  · have hu : u=2 ∨ u=4 := Classical.byContradiction fun e =>
      h ⟨by omega,by omega,ht,hf.2.2.1⟩
    rcases hu with rfl|rfl
    · exact ⟨4,four_lost hf.2.2.1,by decide,linked_double (by decide : 0<2)⟩
    · exact False.elim (hf.1 rfl)
  · exact ⟨_,mem_losses.mpr ⟨ht,hf⟩,(three_uniform hp).1,linked_step hp⟩

/-- In a component that does not feed a new cycle, a vertex either
is a lost index or forces two different losses in its component. -/
theorem loss_alternative {s : List Nat} {x : Nat} (hx : x∈s) (hp : 0<x) (hn : ¬ OtherBasin x) :
    x∈losses s ∨ ∃ a∈losses s, ∃ b∈losses s, a≠b ∧ Linked x a ∧ Linked x b := by
  by_cases h : FullIndex s x
  · right
    apply Classical.byContradiction
    intro no
    have inside (j : Nat) : steps j x ∈ s ∧ FullIndex s (steps j x) := by
      induction j with
      | zero => exact ⟨hx,h⟩
      | succ j ih =>
        obtain ⟨_,_,ha,hb⟩ := ih.2
        refine ⟨ha,?_⟩
        apply Classical.byContradiction
        intro hf
        have hl := (steps_reach (j+1) x).linked hp
        obtain ⟨v,hv,hne,he⟩ := next_loss hl.pos.2 hf hb
        exact no ⟨_,mem_losses.mpr ⟨ha,hf⟩,v,hv,hne,hl,hl.trans he⟩
    apply hn
    constructor
    · apply Classical.byContradiction
      intro hnc
      have he := no_repeat_iff_escapes.mp ((no_repeat_iff_acyclic hp).mpr hnc)
      obtain ⟨i,hi⟩ := he (s.max (List.ne_nil_of_mem hx))
      exact Nat.not_lt_of_ge (List.le_max_of_mem (inside i).1) (hi i (Nat.le_refl _))
    · intro h₁
      obtain ⟨i,hi⟩ := (h₁.trans (show Reaches 1 4 from .prev .refl)).atTime
      exact (inside i).2.2.1 hi
  · exact .inl (mem_losses.mpr ⟨hx,h⟩)

theorem one_loss {s : List Nat} {x : Nat} (hx : x∈s) (hp : 0<x) (hn : ¬ OtherBasin x) :
    ∃ a∈losses s, Linked x a := by
  rcases loss_alternative hx hp hn with h|⟨a,ha,_,_,_,he,_⟩
  · exact ⟨x,h,.refl hp⟩
  · exact ⟨a,ha,he⟩

theorem two_losses {s : List Nat} {x y : Nat} (hx : x∈s) (hy : y∈s)
    (hne : x≠y) (h : Linked x y) (hn : ¬ OtherBasin x) :
    ∃ a∈losses s, ∃ b∈losses s, a≠b ∧ Linked x a ∧ Linked x b := by
  rcases loss_alternative hx h.pos.1 hn with ha|ha
  · rcases loss_alternative hy h.pos.2 (fun g => hn (g.transfer h.symm)) with hb|hb
    · exact ⟨x,ha,y,hb,hne,.refl h.pos.1,h⟩
    · obtain ⟨a,h₁,b,h₂,h₃,h₄,h₅⟩ := hb
      exact ⟨a,h₁,b,h₂,h₃,h.trans h₄,h.trans h₅⟩
  · exact ha

theorem rank_zero_iff {x : Nat} (hx : 0<x) : RankAtMost [x] 0 ↔ OtherBasin x := by
  refine ⟨fun h => ?_,OtherBasin.zero⟩
  obtain ⟨s,_,i,hl⟩ := rank_le_iff.mp h
  apply Classical.byContradiction
  intro hn
  obtain ⟨_,ha,_⟩ := one_loss (i (by simp : x∈[x])) hx hn
  have := List.length_pos_of_mem ha
  omega

theorem rank_anchor_lower {s : List Nat} {d : Nat} (h₂ : 2∈s) (h₄ : 4∈s)
    (h : RankAtMost s d) : 2≤d := by
  obtain ⟨t,_,i,hl⟩ := rank_le_iff.mp h
  have he : [2,4] ⊆ losses t := by simp [List.cons_subset,two_lost (i h₂),four_lost (i h₄)]
  exact Nat.le_trans ((by decide : [2,4].Nodup).length_le_of_subset he) hl

theorem rank_anchored_iff {x : Nat} (hx : 0<x) : RankAtMost [2,4,x] 2 ↔ Cyclic x := by
  refine ⟨fun h => ?_,Cyclic.anchored⟩
  obtain ⟨s,_,i,hl⟩ := rank_le_iff.mp h
  apply Classical.byContradiction
  intro hn
  obtain ⟨a,ha,he⟩ := one_loss (i (by simp : x∈[2,4,x])) hx (fun g => hn g.1)
  have h₂ := two_lost (i (by simp : 2∈[2,4,x]))
  have h₄ := four_lost (i (by simp : 4∈[2,4,x]))
  have n₂ : a≠2 := by rintro rfl; exact hn ⟨_,he,.prev (.prev .refl)⟩
  have n₄ : a≠4 := by rintro rfl; exact hn ⟨_,he,.prev (.prev .refl)⟩
  have hd : [a,2,4].Nodup := by simp [n₂,n₄]
  have he' : [a,2,4] ⊆ losses s := by simp [List.cons_subset,ha,h₂,h₄]
  have := hd.length_le_of_subset he'
  simp at this
  omega

/-- In the component of 1 the two ranks are (1,2). A different
cycle gives (0,2) throughout its basin. Escape gives (1,3). -/
theorem rank_trichotomy {x : Nat} (hx : 0<x) :
    (Reaches x 1 ∧ RankIs [x] 1 ∧ RankIs [2,4,x] 2) ∨
    (OtherBasin x ∧ RankIs [x] 0 ∧ RankIs [2,4,x] 2) ∨
    (Escapes x ∧ RankIs [x] 1 ∧ RankIs [2,4,x] 3) := by
  have one (hn : ¬ OtherBasin x) : RankIs [x] 1 := by
    refine ⟨rank_single hx,?_⟩
    intro j hj
    cases j with
    | zero => exact False.elim (hn ((rank_zero_iff hx).mp hj))
    | succ j => omega
  have two (hc : Cyclic x) : RankIs [2,4,x] 2 :=
    ⟨hc.anchored,fun _ h => rank_anchor_lower (by simp) (by simp) h⟩
  by_cases hc : Cyclic x
  · by_cases h₁ : Reaches x 1
    · exact .inl ⟨h₁,one (fun h => h.2 h₁),two hc⟩
    · have h : OtherBasin x := ⟨hc,h₁⟩
      exact .inr (.inl ⟨h,⟨h.zero,fun _ _ => Nat.zero_le _⟩,two hc⟩)
  · refine .inr (.inr ⟨no_repeat_iff_escapes.mp ((no_repeat_iff_acyclic hx).mpr hc),
      one (fun h => hc h.1),⟨rank_trivial (s := [2,4,x]) (by simp [hx]),?_⟩⟩)
    intro j hj
    apply Nat.lt_of_not_ge
    intro hj'
    obtain ⟨s,hs,i,k,hk,hl⟩ := hj
    exact hc ((rank_anchored_iff hx).mp ⟨s,hs,i,k,hk,Nat.le_trans hl hj'⟩)

end Collatz
