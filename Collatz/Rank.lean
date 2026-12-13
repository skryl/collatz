import Collatz.RankLower

/-!
# Exact minimum deficit, using only unordered triples

The rank of a finite set of terminals is the maximum number one can
select by taking at most two per component and taking none from
components of other cycles. In particular, Collatz is equivalent to
rank exactly two for every choice of three distinct terminals.
-/
namespace Collatz

open scoped Classical

private theorem one_component_basis {x : Nat} {s : List Nat} (hx : x∈s)
    (h : ∀ y∈s, Linked x y) :
    ∃ b : List Nat, b ⊆ s ∧ Independent b ∧ RankAtMost s b.length := by
  have hp := (h _ hx).pos.1
  by_cases hn : OtherBasin x
  · exact ⟨[],by simp,.empty,rank_other hn h⟩
  by_cases hy : ∃ y∈s, x≠y
  · obtain ⟨y,he,hne⟩ := hy
    have hl := h _ he
    exact ⟨[x,y],by simp [List.cons_subset,hx,he],
      .pair hp hl.pos.2 hn (fun g => hn (g.transfer hl.symm)) hne,rank_component hp h⟩
  · have sub : s ⊆ [x] := by
      intro y he
      have eq : x=y := Classical.byContradiction fun hne => hy ⟨y,he,hne⟩
      simp [eq]
    exact ⟨[x],by simp [List.cons_subset,hx],.single hp hn,(rank_single hp).restrict sub⟩

private theorem basis_upper (k : Nat) {s : List Nat} (hk : s.length≤k)
    (hp : ∀ x∈s, 0<x) : ∃ b : List Nat, b ⊆ s ∧ Independent b ∧ RankAtMost s b.length := by
  induction k generalizing s with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hk)
    exact ⟨[],by simp,.empty,rank_empty⟩
  | succ k ih =>
    cases s with
    | nil => exact ⟨[],by simp,.empty,rank_empty⟩
    | cons x s =>
      let p := x::s.filter (fun y => decide (Linked x y))
      let q := s.filter (fun y => !decide (Linked x y))
      have mp (z) : z∈p ↔ z=x ∨ z∈s ∧ Linked x z := by simp [p]
      have mq (z) : z∈q ↔ z∈s ∧ ¬ Linked x z := by simp [q]
      have h₁ : p ⊆ x::s := by
        intro z hz
        exact List.mem_cons.mpr (((mp z).mp hz).imp_right And.left)
      have h₂ : q ⊆ x::s := fun _ hz => List.mem_cons_of_mem _ ((mq _).mp hz).1
      have h₃ : x::s ⊆ p++q := by
        intro z hz
        rw [List.mem_append,mp,mq]
        have := List.mem_cons.mp hz
        grind
      have h₄ (z) (hz : z∈p) : Linked x z := by
        rcases (mp z).mp hz with rfl|h
        · exact .refl (hp _ (by simp))
        · exact h.2
      obtain ⟨b,hb,hi,hr⟩ := one_component_basis ((mp x).mpr (.inl rfl)) h₄
      have kq : q.length≤k := Nat.le_trans (List.length_filter_le _ _) (by simpa using hk)
      obtain ⟨c,hc,hj,ht⟩ := ih kq (fun _ he => hp _ (h₂ he))
      refine ⟨b++c,List.append_subset.mpr ⟨List.Subset.trans hb h₁,List.Subset.trans hc h₂⟩,
        hi.append hj ?_,by rw [List.length_append]; exact (hr.append ht).restrict h₃⟩
      intro a ha d hd he
      exact ((mq d).mp (hc hd)).2 ((h₄ a (hb ha)).trans he)

/-- An independent subset attains the minimum over all finite supersets. -/
theorem rank_basis {s : List Nat} (hp : ∀ x∈s, 0<x) :
    ∃ b : List Nat, b ⊆ s ∧ Independent b ∧ RankIs s b.length := by
  obtain ⟨b,hb,hi,hr⟩ := basis_upper _ (Nat.le_refl _) hp
  exact ⟨b,hb,hi,hr,fun _ h => hi.rank_bound hb h⟩

theorem rank_formula {s : List Nat} (hp : ∀ x∈s, 0<x) (d : Nat) :
    RankAtMost s d ↔ ∀ b, b ⊆ s → Independent b → b.length≤d := by
  constructor
  · exact fun hr _ hb hi => hi.rank_bound hb hr
  · intro h
    obtain ⟨b,hb,hi,hr⟩ := rank_basis hp
    obtain ⟨t,ht,i,j,hj,hl⟩ := hr.1
    exact ⟨t,ht,i,j,hj,Nat.le_trans hl (h b hb hi)⟩

theorem rank_independent_iff {s : List Nat} (hs : VertexSet s) :
    RankIs s s.length ↔ Independent s := by
  constructor
  · intro h
    obtain ⟨b,hb,hi,hr⟩ := rank_basis hs.2
    have hl := h.unique hr
    have hsub : s ⊆ b := by
      intro x hx
      apply Classical.byContradiction
      intro hn
      have hd := List.nodup_cons.mpr ⟨hn,hi.distinct⟩
      have he := hd.length_le_of_subset (List.cons_subset.mpr ⟨hx,hb⟩)
      rw [List.length_cons] at he
      omega
    exact ⟨hs.1,fun _ e => hi.allowed _ (hsub e),fun _ a _ b _ c =>
      hi.two _ (hsub a) _ (hsub b) _ (hsub c)⟩
  · intro h
    exact ⟨rank_trivial hs.2,fun _ hr => h.rank_bound (fun _ e => e) hr⟩

theorem reaches_one_iff_ranks {x : Nat} (hx : 0<x) :
    Reaches x 1 ↔ RankIs [x] 1 ∧ RankIs [1,2,4,x] 2 := by
  rw [rank_triangle_iff]
  constructor
  · intro h
    have hn : ¬ OtherBasin x := fun g => g.2 h
    have hi := Independent.single hx hn
    have hc : Cyclic x := ⟨1,h.linked hx,.prev (.prev .refl)⟩
    exact ⟨⟨rank_single hx,fun _ hr => hi.rank_bound (fun _ e => e) hr⟩,
      hc.anchored,fun _ hr => rank_anchor_lower (by simp) (by simp) hr⟩
  · rintro ⟨h,g⟩
    apply Classical.byContradiction
    intro hn
    have hc := (rank_anchored_iff hx).mp g.1
    exact Nat.not_succ_le_zero 0 (h.2 _ ((rank_zero_iff hx).mpr ⟨hc,hn⟩))

/-- The terminals range over arbitrary distinct positive vertices.
They need not form a hyperedge. The right hand side refers only to
unordered triple incidence and counting finite sets. -/
theorem conjecture_iff_rank_two :
    Conjecture ↔ ∀ x y z, 0<x → 0<y → 0<z → x≠y → x≠z → y≠z → RankIs [x,y,z] 2 := by
  constructor
  · intro h x y z hx hy hz hxy _ _
    have hp : ∀ a∈[x,y,z], 0<a := by simp [hx,hy,hz]
    have hi := Independent.pair hx hy (fun e => e.2 (h _ hx)) (fun e => e.2 (h _ hy)) hxy
    exact ⟨rank_component hx (fun _ e => (connected_iff_conjecture.mpr h) _ _ hx (hp _ e)),
      fun _ hr => hi.rank_bound (by simp [List.cons_subset]) hr⟩
  · intro h x hx
    by_cases e : x=2 ∨ x=4
    · rcases e with rfl|rfl
      · exact .prev .refl
      · exact .prev (.prev .refl)
    have hc := (rank_anchored_iff hx).mp
      (h 2 4 x (by decide) (by decide) hx (by decide) (by omega) (by omega)).1
    apply Classical.byContradiction
    intro hn
    have ho : OtherBasin x := ⟨hc,hn⟩
    obtain ⟨a,b,c⟩ := three_uniform hx
    have hr := h x _ _ hx (step_pos hx) (step_pos (step_pos hx)) a b c
    have g : ∀ u∈[x,step x,step (step x)], Linked x u := by
      intro u hu
      simp at hu
      rcases hu with rfl|rfl|rfl
      · exact .refl hx
      · exact linked_step hx
      · exact (linked_step hx).trans (linked_step (step_pos hx))
    exact Nat.not_succ_le_zero _ (hr.2 0 (rank_other ho g))

end Collatz
