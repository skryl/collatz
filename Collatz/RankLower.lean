import Collatz.RankUpper

/-!
# An independent set forces as many lost indices

Select no vertices in a basin of another cycle, and at most two from
each remaining component. Any finite extension has at least one lost
index per selected vertex, with the losses chosen injectively.
-/
namespace Collatz

open scoped Classical

structure Independent (s : List Nat) : Prop where
  distinct : s.Nodup
  allowed : ∀ x∈s, 0<x ∧ ¬ OtherBasin x
  two : ∀ a∈s, ∀ b∈s, ∀ c∈s, a<b → b<c → Linked a b → Linked b c → False

theorem Independent.empty : Independent [] := by
  constructor <;> simp

theorem Independent.single {x : Nat} (hx : 0<x) (hn : ¬ OtherBasin x) : Independent [x] := by
  constructor <;> simp [hx,hn]

theorem Independent.pair {x y : Nat} (hx : 0<x) (hy : 0<y) (hn : ¬ OtherBasin x)
    (hm : ¬ OtherBasin y) (hne : x≠y) : Independent [x,y] := by
  refine ⟨by simp [hne],by simp [hx,hy,hn,hm],?_⟩
  intro a ha b hb c hc
  simp at ha hb hc
  omega

theorem Independent.append {s t : List Nat} (h : Independent s) (g : Independent t)
    (hsep : ∀ x∈s, ∀ y∈t, ¬ Linked x y) : Independent (s++t) := by
  constructor
  · refine List.nodup_append.mpr ⟨h.distinct,g.distinct,?_⟩
    rintro x hx y hy rfl
    exact hsep _ hx _ hy (.refl (h.allowed _ hx).1)
  · intro x hx
    exact (List.mem_append.mp hx).elim (h.allowed x) (g.allowed x)
  · intro a ha b hb c hc hab hbc hl hr
    rcases List.mem_append.mp hb with hs|ht
    · have ha' := (List.mem_append.mp ha).resolve_right (fun he => hsep _ hs _ he hl.symm)
      have hc' := (List.mem_append.mp hc).resolve_right (fun he => hsep _ hs _ he hr)
      exact h.two _ ha' _ hs _ hc' hab hbc hl hr
    · have ha' := (List.mem_append.mp ha).resolve_left (fun he => hsep _ he _ ht hl)
      have hc' := (List.mem_append.mp hc).resolve_left (fun he => hsep _ he _ ht hr.symm)
      exact g.two _ ha' _ ht _ hc' hab hbc hl hr

private def Earlier (s : List Nat) (x : Nat) : Prop := ∃ y∈s, y<x ∧ Linked y x

private theorem choose_loss {s t : List Nat} (h : Independent s) (i : s ⊆ t)
    (x : Nat) (hx : x∈s) :
    ∃ a∈losses t, Linked x a ∧ (Earlier s x ↔ Earlier (losses t) a) := by
  obtain ⟨hp,hn⟩ := h.allowed x hx
  by_cases e : Earlier s x
  · obtain ⟨y,hy,hlt,hl⟩ := e
    obtain ⟨a,ha,b,hb,hne,hxa,hxb⟩ := two_losses (i hx) (i hy) (by omega) hl.symm hn
    have he : Earlier s x := ⟨y,hy,hlt,hl⟩
    rcases Nat.lt_or_gt_of_ne hne with hlt|hlt
    · exact ⟨b,hb,hxb,iff_of_true he ⟨a,ha,hlt,hxa.symm.trans hxb⟩⟩
    · exact ⟨a,ha,hxa,iff_of_true he ⟨b,hb,hlt,hxb.symm.trans hxa⟩⟩
  · let ys := (losses t).filter (fun a => decide (Linked x a))
    have mem (a : Nat) : a∈ys ↔ a∈losses t ∧ Linked x a := by simp [ys]
    obtain ⟨a,ha,he⟩ := one_loss (i hx) hp hn
    have ne := List.ne_nil_of_mem ((mem a).mpr ⟨ha,he⟩)
    obtain ⟨hm,hx'⟩ := (mem _).mp (List.min_mem ne)
    refine ⟨_,hm,hx',iff_of_false e ?_⟩
    rintro ⟨b,hb,hlt,hl⟩
    exact Nat.not_lt_of_ge (List.min_le_of_mem ((mem _).mpr ⟨hb,hx'.trans hl.symm⟩)) hlt

theorem Independent.loss_bound {s t : List Nat} (h : Independent s) (i : s ⊆ t) :
    s.length ≤ (losses t).length := by
  have H (x : Nat) : ∃ a, x∈s → a∈losses t ∧ Linked x a ∧
      (Earlier s x ↔ Earlier (losses t) a) := by
    by_cases hx : x∈s
    · obtain ⟨a,ha⟩ := choose_loss h i x hx
      exact ⟨a,fun _ => ha⟩
    · exact ⟨0,fun e => False.elim (hx e)⟩
  obtain ⟨f,hf⟩ := Classical.skolem.mp H
  have split (x) (hx : x∈s) (y) (hy : y∈s) (lt : x<y) (eq : f x=f y) : False := by
    obtain ⟨_,gx,ex⟩ := hf x hx
    obtain ⟨_,gy,ey⟩ := hf y hy
    rw [eq] at gx ex
    have hl := gx.trans gy.symm
    obtain ⟨a,ha,ha',hl'⟩ := ex.mpr (ey.mp ⟨x,hx,lt,hl⟩)
    exact h.two a ha x hx y hy ha' lt hl' hl
  have hn : (s.map f).Nodup := by
    apply map_distinct h.distinct
    intro x hx y hy eq
    exact Nat.le_antisymm (Nat.le_of_not_gt fun g => split y hy x hx g eq.symm)
      (Nat.le_of_not_gt fun g => split x hx y hy g eq)
  have sub : s.map f ⊆ losses t := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    exact (hf _ hx).1
  simpa using hn.length_le_of_subset sub

theorem Independent.rank_bound {s t : List Nat} {d : Nat} (h : Independent s)
    (i : s ⊆ t) (hr : RankAtMost t d) : s.length ≤ d := by
  obtain ⟨u,_,j,hl⟩ := rank_le_iff.mp hr
  exact Nat.le_trans (h.loss_bound (List.Subset.trans i j)) hl

end Collatz
