import Collatz.Sharpness
import Collatz.Count
import Collatz.PowerGrid

/-!
# Thin rays are the only source of small outer boundaries

For a set P of vertices the boundary is measured in the whole
three-uniform hypergraph, even for neighbors outside P. P supports
finite sets of arbitrarily small boundary ratio precisely when it
contains arbitrarily long stretches of doubling multiples of three.
-/
namespace Collatz

def SmallBoundaries (P : Nat → Prop) : Prop :=
  ∀ D : Nat, ∃ s f : List Nat, s.Nodup ∧ (∀ x ∈ s, 0<x ∧ P x) ∧
    CoversBoundary Together s f ∧ D*f.length < s.length

def RayBlock (P : Nat → Prop) (L : Nat) : Prop :=
  ∃ a, 0<a ∧ a%3=0 ∧ ∀ i, i<L → P (2^i*a)

private theorem ray_up {x y : Nat} (hx : x%3=0) (h : step y=x) : y=2*x := by
  have := predecessor_cases h
  omega

/-- A segment of a thin ray has at most four exterior neighbors. -/
theorem RayBlock.boundary {P : Nat → Prop} {L : Nat} (h : RayBlock P L) :
    ∃ s f : List Nat, s.Nodup ∧ s.length=L ∧ f.length=4 ∧ (∀ x ∈ s, 0<x ∧ P x) ∧
      CoversBoundary Together s f := by
  obtain ⟨a,ha,hu,hp⟩ := h
  let s := (List.range L).map (fun i => 2^i*a)
  have pos (i : Nat) := Nat.mul_pos (Nat.two_pow_pos i) ha
  have mem (i : Nat) (hi : i<L) : 2^i*a∈s :=
    List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
  have show_mem (x : Nat) (hx : x∈s) : ∃ i, i<L ∧ x=2^i*a := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact ⟨i,List.mem_range.mp hi,rfl⟩
  have up (x) (hx : x∈s) : 2*x∈s ∨ 2*x=2^L*a := by
    obtain ⟨i,hi,rfl⟩ := show_mem x hx
    rw [← Nat.mul_assoc,← Nat.pow_succ']
    rcases Nat.lt_or_eq_of_le (show i+1≤L by omega) with hi|hi
    · exact .inl (mem _ hi)
    · exact .inr (by rw [← hi])
  have down (x) (hx : x∈s) : step x∈s ∨ step x=step a := by
    obtain ⟨i,hi,rfl⟩ := show_mem x hx
    cases i with
    | zero => simp
    | succ i =>
      rw [Nat.pow_succ',Nat.mul_assoc,step_double]
      exact .inl (mem _ (by omega))
  refine ⟨s,[step a,step (step a),2^L*a,2^(L+1)*a],?_,by simp [s],rfl,?_,?_⟩
  · apply map_distinct List.nodup_range
    intro i _ j _ he
    exact (Nat.pow_right_inj (by decide : 1<2)).mp (Nat.eq_of_mul_eq_mul_right ha he)
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := show_mem x hx
    exact ⟨pos _,hp i hi⟩
  · intro x hx y hy
    have hm : x%3=0 := by
      obtain ⟨i,_,e⟩ := show_mem x hx
      rw [e,Nat.mul_mod,hu,Nat.mul_zero]
    rcases hy.arc with e|e|e|e
    · rw [← e]
      exact (down x hx).imp_right (by intro h; simp [h])
    · rw [ray_up hm e]
      exact (up x hx).imp_right (by intro h; simp [h])
    · rw [← e]
      rcases down x hx with g|g
      · exact (down _ g).imp_right (by intro h; simp [h])
      · simp [g]
    · have h₁ := ray_up hm e
      rw [ray_up (by omega : (2*x)%3=0) h₁]
      rcases up x hx with g|g
      · exact (up _ g).imp_right (by intro h; simp [h])
      · simp [g,Nat.pow_succ',Nat.mul_assoc]

/-- The unit vertices in an arbitrary finite set are controlled by
the boundary even if the set contains long stretches of thin rays. -/
theorem boundary_units {s f : List Nat} (hn : s.Nodup) (hc : CoversBoundary Together s f) :
    2*(s.filter (fun x => decide (x%3≠0))).length ≤ 5*f.length := by
  apply core_expansion (hn.sublist List.filter_sublist)
  · intro x hx
    exact of_decide_eq_true (List.mem_filter.mp hx).2
  · intro x hx y hy
    rcases hc _ (List.mem_filter.mp hx).1 _ hy.together with h|h
    · exact .inl (List.mem_filter.mpr ⟨h,decide_eq_true hy.2.1⟩)
    · exact .inr h

private theorem no_segment_count {s f : List Nat} {L : Nat} (hn : s.Nodup)
    (hp : ∀ x ∈ s, 0<x) (hc : CoversBoundary Together s f)
    (hh : ¬ RayBlock (fun x => x∈s) L) :
    (s.filter (fun x => !decide (x%3≠0))).length ≤ f.length*L := by
  cases L with
  | zero => exact False.elim (hh ⟨3,by decide,by decide,by simp⟩)
  | succ L =>
    let ms := s.filter (fun x => !decide (x%3≠0))
    have cover : ∀ x∈ms, ∃ y, y∈f ∧ ∃ i, i≤L ∧ steps i y=x := by
      intro x hx
      obtain ⟨hxs,he⟩ := List.mem_filter.mp hx
      have hu : x%3=0 := by simpa using he
      have hl := hp x hxs
      obtain ⟨d,hd⟩ := Classical.not_forall.mp
        (show ¬ ∀ i, i<L+1 → 2^i*x∈s from fun e => hh ⟨x,hl,hu,e⟩)
      have h₀ : ¬ 2^0*x∉s := by simp [hxs]
      have hd' : 2^d*x∉s := by
        intro g
        exact hd (fun _ => g)
      have hle : d<L+1 := Classical.byContradiction fun n => hd fun h => False.elim (n h)
      obtain ⟨i,hi,g,k⟩ := crossing (P := fun j => 2^j*x∉s) h₀ hd'
      have eq : step (2^(i+1)*x)=2^i*x := by rw [Nat.pow_succ',Nat.mul_assoc,step_double]
      have ht : Together (2^i*x) (2^(i+1)*x) := by
        rw [← eq]
        exact (neighbor_step (Nat.mul_pos (Nat.two_pow_pos _) hl)).together.symm
      have hf := (hc _ (Classical.byContradiction g) _ ht).resolve_left k
      exact ⟨_,hf,i+1,by omega,steps_halve _ _⟩
    obtain ⟨ys,hy,hl,hf⟩ := count_cover (B := L) (P := fun y => y∈f)
      (hn.sublist (List.filter_sublist (p := fun x => !decide (x%3≠0)))) steps cover
    have hsub : ys ⊆ f := fun _ h => hf _ h
    exact Nat.le_trans hl (Nat.mul_le_mul_right _ (hy.length_le_of_subset hsub))

/-- If a set contains no run of length L, the outer boundary has
at least two vertices for every 2L+5 vertices of the set. -/
theorem boundary_rays {s f : List Nat} {L : Nat} (hn : s.Nodup)
    (hp : ∀ x ∈ s, 0<x) (hc : CoversBoundary Together s f)
    (hh : ¬ RayBlock (fun x => x∈s) L) :
    2*s.length ≤ (2*L+5)*f.length := by
  have he := (List.filter_append_perm (fun x => decide (x%3≠0)) s).length_eq
  rw [List.length_append] at he
  have hm := no_segment_count hn hp hc hh
  have hu := boundary_units hn hc
  rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_comm L]
  omega

theorem small_boundaries_iff {P : Nat → Prop} :
    SmallBoundaries P ↔ ∀ L, RayBlock P L := by
  constructor
  · intro h L
    obtain ⟨s,f,hn,hp,hc,hl⟩ := h (2*L+5)
    have he : RayBlock (fun x => x∈s) L := Classical.byContradiction fun g => by
      have := boundary_rays hn (fun _ e => (hp _ e).1) hc g
      omega
    obtain ⟨a,ha,hu,hw⟩ := he
    exact ⟨a,ha,hu,fun i hi => (hp _ (hw i hi)).2⟩
  · intro h D
    obtain ⟨s,f,hn,hl,hf,hp,hc⟩ := (h (D*4+1)).boundary
    exact ⟨s,f,hn,hp,hc,by rw [hl,hf]; omega⟩

theorem tail_small_boundaries {N x : Nat} (hx : N<x) : SmallBoundaries (Tail N x) := by
  have ha : ∃ a, Tail N x a ∧ a%3=0 := by
    by_cases h : Rich N x
    · obtain ⟨M,H⟩ := h.window 0 3 0 1 (by decide) (by decide)
      obtain ⟨j,_,hg⟩ := H M (Nat.le_refl _)
      exact ⟨_,hg 0 (by decide),by omega⟩
    · exact ⟨x,.refl hx,Classical.byContradiction fun g => h ⟨x,.refl hx,g⟩⟩
  obtain ⟨a,ht,hu⟩ := ha
  apply small_boundaries_iff.mpr
  exact fun _ => ⟨a,ht.linked.pos.2,hu,fun i _ => ht.trans (tail_scale ht.above.2 i)⟩

theorem component_small_boundaries {x : Nat} (hx : 0<x) : SmallBoundaries (Linked x) := by
  rw [show Linked x=Tail 0 x from funext fun _ => propext tail_zero_iff.symm]
  exact tail_small_boundaries hx

end Collatz
