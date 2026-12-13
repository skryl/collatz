import Collatz.Elimination
import Collatz.Multiplicity

/-!
# Finite witnesses for individual periodic vertices

Take the graph where two vertices are adjacent when they lie in a
common triple. Finite induced subgraphs of minimum degree three see
only vertices on cycles disjoint from 1. Minimum degree four detects
whole cycles. No nonempty finite induced subgraph has minimum degree
five. Tests use the neighbors in the set, regardless of where the
third vertex witnessing co-occurrence lies.
-/
namespace Collatz

def OtherCycle (x : Nat) : Prop := 0<x ∧ Reaches (step x) x ∧ ¬ Reaches x 1

def MinDegree (d : Nat) (s : List Nat) : Prop :=
  ∀ x ∈ s, ∃ ns : List Nat, ns.Nodup ∧ d≤ns.length ∧ ∀ y∈ns, y∈s ∧ Together x y

def FiniteCore (d x : Nat) : Prop := ∃ s : List Nat, x∈s ∧ MinDegree d s

theorem MinDegree.weaken {s : List Nat} {k d : Nat} (h : MinDegree d s)
    (hk : k≤d) : MinDegree k s := by
  intro x hx
  obtain ⟨ns,hn,hl,he⟩ := h x hx
  exact ⟨ns,hn,Nat.le_trans hk hl,he⟩

private theorem too_many {s : List Nat} {x : Nat} (h : MinDegree 3 s) (hx : x∈s)
    (a b : Nat) (hm : ∀ y ∈ s, Together x y → y=a ∨ y=b) : False := by
  obtain ⟨ns,hn,hl,he⟩ := h _ hx
  have sub : ns ⊆ [a,b] := by
    intro y hy
    simpa using hm y (he _ hy).1 (he _ hy).2
  have := hn.length_le_of_subset sub
  simp at this
  omega

private theorem periodic_of_three {s : List Nat} (h : MinDegree 3 s) (x : Nat) (hx : x∈s) :
    Reaches (step x) x := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨a,ha,hf⟩ := finite_source ⟨x,hx,hn⟩
  apply too_many h ha (step a) (step (step a))
  intro y hy ht
  rcases ht.arc with e|e|e|e
  · exact .inl e.symm
  · exact False.elim (hf y hy (by rw [e]; exact .refl))
  · exact .inr e.symm
  · exact False.elim (hf y hy (.prev (by rw [e]; exact .refl)))

theorem MinDegree.other {s : List Nat} (h : MinDegree 3 s) {x : Nat} (hx : x∈s) :
    OtherCycle x := by
  obtain ⟨ns,_,hl,he⟩ := h _ hx
  have hp : 0<x := by
    cases ns with
    | nil => simp at hl
    | cons a ns => exact (he a (by simp)).2.pos.1
  have hc := periodic_of_three h x hx
  refine ⟨hp,hc,?_⟩
  intro hr
  have hs : Reaches 1 x := periodic_return hc hr
  have known (y) (hy : y∈s) (ht : Together x y) : y=1 ∨ y=2 ∨ y=4 := by
    have hxy : Linked x y := by
      obtain ⟨_,_,_,_,_,hn,hx',hy',_⟩ := ht
      exact .edge hn hx' hy'
    exact from_one (periodic_return (periodic_of_three h y hy)
      ((hxy.iff_of_invariant reaches_one_invariant).mp hr))
  apply too_many h hx (step x) (step (step x))
  intro y hy ht
  have := known _ hy ht
  have := ht.ne
  rcases from_one hs with rfl|rfl|rfl <;> simp [step] <;> omega

private theorem multiple_return {x k : Nat} (h : steps k x=x) (n : Nat) :
    steps (n*k) x=x := by
  induction n with
  | zero => simp [steps]
  | succ n ih => rw [Nat.succ_mul,steps_add,ih,h]

theorem periodic_injective {x y : Nat} (hx : Reaches (step x) x)
    (hy : Reaches (step y) y) (he : step x=step y) : x=y := by
  obtain ⟨i,hi⟩ := hx.atTime
  obtain ⟨j,hj⟩ := hy.atTime
  have h₁ := multiple_return (show steps (1+i) x=x by rw [steps_add]; exact hi) (1+j)
  have h₂ := multiple_return (show steps (1+j) y=y by rw [steps_add]; exact hj) (1+i)
  rw [Nat.mul_comm] at h₂
  have h := steps_persist (i := 1) he
    (show 1≤(1+j)*(1+i) from Nat.mul_pos (by omega) (by omega))
  exact h₁.symm.trans (h.trans h₂)

theorem OtherCycle.previous {x : Nat} (hx : OtherCycle x) :
    ∃ p, OtherCycle p ∧ step p=x := by
  obtain ⟨s,hs,hp,_,hb⟩ := periodic_orbit hx.1 hx.2.1
  obtain ⟨p,h,he⟩ := hb _ hs
  obtain ⟨hu,hr⟩ := hp _ h
  exact ⟨p,⟨hu,periodic_downstream hx.2.1 hr,fun g => hx.2.2 (hr.trans g)⟩,he⟩

private theorem previous_four {x p q : Nat} (hx : OtherCycle x) (hp : OtherCycle p)
    (hq : OtherCycle q) (e : step p=x) (f : step q=p) :
    [q,p,step x,step (step x)].Nodup := by
  have diff : step (step (step x))≠x := by
    intro hc
    apply hx.2.2
    rcases (return_three hx.1).mp hc with rfl|rfl|rfl
    · exact .refl
    · exact .prev .refl
    · exact .prev (.prev .refl)
  have := no_four_return hx.1
  have := three_uniform hx.1
  have := three_uniform hp.1
  have := three_uniform hq.1
  simp
  grind

private theorem neighbors_four {x p q y : Nat} (hp : OtherCycle p) (hq : OtherCycle q)
    (e : step p=x) (f : step q=p) (hy : OtherCycle y) (ht : Together x y) :
    y∈[q,p,step x,step (step x)] := by
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rcases ht.arc with h|h|h|h
  · exact .inr (.inr (.inl h.symm))
  · exact .inr (.inl (periodic_injective hy.2.1 hp.2.1 (h.trans e.symm)))
  · exact .inr (.inr (.inr h.symm))
  · have g := periodic_injective (periodic_downstream hy.2.1 (.prev .refl)) hp.2.1
      (h.trans e.symm)
    exact .inl (periodic_injective hy.2.1 hq.2.1 (g.trans f.symm))

theorem degree_four_iff {s : List Nat} : MinDegree 4 s ↔
    ∀ x∈s, OtherCycle x ∧ step x∈s ∧ ∃ p∈s, step p=x := by
  constructor
  · intro h x hx
    have other {v} (hv : v∈s) := (h.weaken (by decide : 3≤4)).other hv
    have hc := other hx
    obtain ⟨p,hp,e⟩ := hc.previous
    obtain ⟨q,hq,f⟩ := hp.previous
    obtain ⟨ns,hn,hl,he⟩ := h _ hx
    have sub : ns ⊆ [q,p,step x,step (step x)] := by
      intro y hy
      exact neighbors_four hp hq e f (other (he y hy).1) (he y hy).2
    have full : [q,p,step x,step (step x)] ⊆ s := by
      intro y hy
      have hyn : y∈ns := Classical.byContradiction fun g => by
        have hd := List.nodup_cons.mpr ⟨g,hn⟩
        have bound := hd.length_le_of_subset (List.cons_subset.mpr ⟨hy,sub⟩)
        simp at bound
        omega
      exact (he y hyn).1
    exact ⟨hc,full (by simp),p,full (by simp),e⟩
  · intro h x hx
    obtain ⟨hc,ht,p,hp,e⟩ := h _ hx
    obtain ⟨hpc,_,q,hq,f⟩ := h _ hp
    have hqc := (h q hq).1
    have a : Together x p := by rw [← e]; exact (neighbor_step hpc.1).together.symm
    have b : Together x q := by
      rw [← e,← f]; exact ⟨_,(triple_step hqc.1).rotate.rotate⟩
    refine ⟨_,previous_four hc hpc hqc e f,Nat.le_refl _,?_⟩
    intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl
    · exact ⟨hq,b⟩
    · exact ⟨hp,a⟩
    · exact ⟨ht,(neighbor_step hc.1).together⟩
    · exact ⟨(h _ ht).2.1,_,(triple_step hc.1).rotate.rotate.swap⟩

theorem finite_four_iff {x : Nat} : FiniteCore 4 x ↔ OtherCycle x := by
  constructor
  · rintro ⟨s,hs,hd⟩
    exact (degree_four_iff.mp hd _ hs).1
  · intro h
    obtain ⟨s,hs,hp,hf,hb⟩ := periodic_orbit h.1 h.2.1
    refine ⟨s,hs,degree_four_iff.mpr ?_⟩
    intro y hy
    obtain ⟨hu,hr⟩ := hp _ hy
    exact ⟨⟨hu,periodic_downstream h.2.1 hr,fun g => h.2.2 (hr.trans g)⟩,hf _ hy,hb _ hy⟩

theorem finite_three_iff {x : Nat} : FiniteCore 3 x ↔ OtherCycle x := by
  constructor
  · rintro ⟨_,hx,h⟩
    exact h.other hx
  · intro h
    obtain ⟨s,hs,hg⟩ := finite_four_iff.mpr h
    exact ⟨s,hs,hg.weaken (by decide)⟩

theorem no_finite_five (x : Nat) : ¬ FiniteCore 5 x := by
  rintro ⟨s,hx,h⟩
  have other {v} (hv : v∈s) := (h.weaken (by decide : 3≤5)).other hv
  obtain ⟨p,hp,e⟩ := (other hx).previous
  obtain ⟨q,hq,f⟩ := hp.previous
  obtain ⟨ns,hn,hl,he⟩ := h _ hx
  have sub : ns ⊆ [q,p,step x,step (step x)] := by
    intro y hy
    exact neighbors_four hp hq e f (other (he y hy).1) (he y hy).2
  have := hn.length_le_of_subset sub
  simp at this
  omega

end Collatz
