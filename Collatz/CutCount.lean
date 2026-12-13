import Collatz.ForwardEnds
import Collatz.Multiplicity
import Collatz.Density

/-!
# Counting pieces after a cut

A finite bound means that no finite list of pairwise separated
representatives exceeds it. This formulation works even if there are
infinitely many original components. We can restrict the calculation
to any union of original components.
-/
namespace Collatz

open scoped Classical

structure Representatives (N : Nat) (S : Nat → Prop) (xs : List Nat) : Prop where
  distinct : xs.Nodup
  member : ∀ x ∈ xs, N<x ∧ S x
  separate : ∀ x ∈ xs, ∀ y ∈ xs, Tail N x y → x=y

def AtMost (N : Nat) (S : Nat → Prop) (K : Nat) : Prop :=
  ∀ xs, Representatives N S xs → xs.length ≤ K

def Exactly (N : Nat) (S : Nat → Prop) (K : Nat) : Prop :=
  AtMost N S K ∧ ∃ xs, Representatives N S xs ∧ xs.length=K

theorem AtMost.cover {N K : Nat} {P Q : Nat → Prop} (h : AtMost N P K)
    (hc : ∀ x, N<x → Q x → ∃ y, P y ∧ Tail N x y) : AtMost N Q K := by
  intro xs hx
  have H (x : Nat) : ∃ y, x ∈ xs → P y ∧ Tail N x y := by
    by_cases he : x ∈ xs
    · obtain ⟨y,hy⟩ := hc x (hx.member x he).1 (hx.member x he).2
      exact ⟨y,fun _ => hy⟩
    · exact ⟨x,fun ha => False.elim (he ha)⟩
  obtain ⟨f,hf⟩ := Classical.skolem.mp H
  rw [← List.length_map (as := xs) f]
  apply h
  constructor
  · apply map_distinct hx.distinct
    intro x h₁ y h₂ e
    have hp := (hf x h₁).2
    rw [e] at hp
    exact hx.separate x h₁ y h₂ (hp.trans (hf y h₂).2.symm)
  · intro y hy
    obtain ⟨x,he,rfl⟩ := List.mem_map.mp hy
    exact ⟨(hf x he).2.above.2,(hf x he).1⟩
  · intro x h₁ y h₂ g
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h₁
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h₂
    exact congrArg f (hx.separate a ha b hb (((hf a ha).2.trans g).trans (hf b hb).2.symm))

theorem atMost_zero {N : Nat} {S : Nat → Prop} :
    AtMost N S 0 ↔ ∀ x, N<x → ¬ S x := by
  constructor
  · intro h x hx hs
    have := h [x] ⟨by simp,by simp [hx,hs],by simp⟩
    simp at this
  · intro h xs hx
    cases xs with
    | nil => simp
    | cons x xs =>
      obtain ⟨h₁,h₂⟩ := hx.member x (by simp)
      exact False.elim (h x h₁ h₂)

/-- Count the gates belonging to the specified set. -/
noncomputable def gateCount (N : Nat) (S : Nat → Prop) :=
  tally S (N/2+1) (N-N/2)

theorem gateCount_all (N : Nat) : gateCount N (fun _ => True) = N-N/2 := by
  unfold gateCount tally
  rw [List.filter_eq_self.mpr (by simp),List.length_range']

theorem gateRepresentatives {S : Nat → Prop} (hS : Invariant S) (N : Nat) :
    ∃ xs, Representatives N S xs ∧ xs.length = gateCount N S ∧
      ∀ x ∈ xs, ¬ Stays N x := by
  obtain ⟨ys,hn,hl,hy⟩ := tally_list S (N/2+1) (N-N/2)
  have hg (y) (h : y ∈ ys) : Gate N y := by
    obtain ⟨_,_,_⟩ := hy y h
    unfold Gate
    omega
  refine ⟨ys.map (2*·),⟨map_distinct hn (by intro a _ b _ he; omega),?_,?_⟩,
    by rw [List.length_map]; exact hl,?_⟩
  · intro x hx
    obtain ⟨y,h,rfl⟩ := List.mem_map.mp hx
    have := (hg y h).2
    exact ⟨this,((linked_double (n := y) (by omega)).iff_of_invariant hS).mp (hy y h).2.2⟩
  · intro x h₁ y h₂ ht
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h₁
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h₂
    rw [(gate_components (hg a ha) (hg b hb)).mp ht]
  · intro x hx hs
    obtain ⟨y,h,rfl⟩ := List.mem_map.mp hx
    exact stays_iff.mp hs ⟨y,(hg y h).exit⟩

private theorem gated_bound {S : Nat → Prop} (hS : Invariant S) (N : Nat) :
    AtMost N (fun x => S x ∧ ¬ Stays N x) (gateCount N S) := by
  have H (x : Nat) : ∃ a, N<x → ¬ Stays N x → FirstExit N x a := by
    by_cases h : ∃ a, FirstExit N x a
    · obtain ⟨a,ha⟩ := h
      exact ⟨a,fun _ _ => ha⟩
    · exact ⟨0,fun _ hn => False.elim (hn (stays_iff.mpr h))⟩
  obtain ⟨f,hf⟩ := Classical.skolem.mp H
  intro xs hs
  have he x hx := hf x (hs.member x hx).1 (hs.member x hx).2.2
  rw [← List.length_map (as := xs) f]
  apply list_le_tally
  · apply map_distinct hs.distinct
    intro x hx y hy eq
    have ha := (exit_iff_gate (hs.member x hx).1).mp (he x hx)
    rw [eq] at ha
    exact hs.separate x hx y hy
      (ha.2.trans ((exit_iff_gate (hs.member y hy).1).mp (he y hy)).2.symm)
  · intro a ha
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    obtain ⟨hl,hu⟩ := ((exit_iff_gate (hs.member x hx).1).mp (he x hx)).1
    have := (hs.member x hx).1
    exact ⟨by omega,by omega,(((he x hx).reaches.linked (by omega)).iff_of_invariant hS).mp
      (hs.member x hx).2.1⟩

private theorem split_size (xs : List Nat) (P : Nat → Prop) :
    xs.length = (xs.filter (fun x => decide (P x))).length +
      (xs.filter (fun x => decide (¬ P x))).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : P x <;> simp [h,ih] <;> omega

private theorem counting {S : Nat → Prop} (hS : Invariant S) (N K : Nat) :
    AtMost N S (gateCount N S + K) ↔ AtMost 0 (fun x => S x ∧ Stays N x) K := by
  constructor
  · intro h xs hx
    obtain ⟨ys,hy,hl,hn⟩ := gateRepresentatives hS N
    have hs x he := (hx.member x he).2.2
    have hd a ha b hb (g : Tail N a b) : False := hn a ha ((hs b hb).transfer g.symm)
    have he : Representatives N S (ys++xs) := by
      constructor
      · refine List.nodup_append.mpr ⟨hy.distinct,hx.distinct,?_⟩
        rintro a ha b hb rfl
        exact hn a ha (hs a hb)
      · intro x hmem
        rcases List.mem_append.mp hmem with hy'|hx'
        · exact hy.member x hy'
        · exact ⟨(hs x hx').above,(hx.member x hx').2.1⟩
      · intro a ha b hb g
        rcases List.mem_append.mp ha with ha|ha <;> rcases List.mem_append.mp hb with hb|hb
        · exact hy.separate a ha b hb g
        · exact False.elim (hd a ha b hb g)
        · exact False.elim (hd b hb a ha g.symm)
        · exact hx.separate a ha b hb (g.weaken (Nat.zero_le _))
    have := h _ he
    rw [List.length_append,hl] at this
    omega
  · intro h xs hx
    rw [split_size xs (Stays N)]
    rw [Nat.add_comm (gateCount N S)]
    apply Nat.add_le_add
    · apply h
      refine ⟨hx.distinct.sublist List.filter_sublist,?_,?_⟩
      · intro x he
        obtain ⟨hx',hs⟩ := List.mem_filter.mp he
        have := (hx.member x hx').1
        exact ⟨by omega,(hx.member x hx').2,of_decide_eq_true hs⟩
      · intro x h₁ y h₂ ht
        obtain ⟨ha,hb⟩ := List.mem_filter.mp h₁
        obtain ⟨hc,hd⟩ := List.mem_filter.mp h₂
        exact hx.separate x ha y hc
          (stays_connected (of_decide_eq_true hb) (of_decide_eq_true hd) ht.linked)
    · apply gated_bound hS
      refine ⟨hx.distinct.sublist List.filter_sublist,?_,?_⟩
      · intro x he
        obtain ⟨hx',hs⟩ := List.mem_filter.mp he
        exact ⟨(hx.member x hx').1,(hx.member x hx').2,of_decide_eq_true hs⟩
      · intro x h₁ y h₂ ht
        exact hx.separate x (List.mem_filter.mp h₁).1 y (List.mem_filter.mp h₂).1 ht

/-- No cycle of this component intersects [1,N]. -/
def Misses (N x : Nat) : Prop := ¬ ∃ a, a≤N ∧ Linked x a ∧ Reaches (step a) a

theorem misses_transfer {N x y : Nat} (h : Linked x y) (g : Misses N x) : Misses N y := by
  rintro ⟨a,ha,e,hc⟩
  exact g ⟨a,ha,h.trans e,hc⟩

/-- The excess over the gate count is precisely the number of original
components whose cycles have not been hit. Acyclic components always count. -/
theorem cut_equation {S : Nat → Prop} (hS : Invariant S) (N K : Nat) :
    AtMost N S (gateCount N S + K) ↔ AtMost 0 (fun x => S x ∧ Misses N x) K := by
  rw [counting hS]
  constructor
  · intro h
    apply h.cover
    rintro x hx ⟨hs,hm⟩
    obtain ⟨y,hy,hg⟩ := (avoiding_iff hx).mpr hm
    exact ⟨y,⟨(hy.iff_of_invariant hS).mp hs,hg⟩,tail_zero_iff.mpr hy⟩
  · intro h
    apply h.cover
    rintro x hx ⟨hs,hg⟩
    exact ⟨x,⟨hs,(avoiding_iff hx).mp ⟨x,.refl hx,hg⟩⟩,.refl hx⟩

/-- If the graph after deletion has at most the minimum number of
pieces, all original components have a cycle meeting the deleted set. -/
theorem minimal_cut_iff (N : Nat) :
    Exactly N (fun _ => True) (N-N/2) ↔ ∀ x, 0<x → ¬ Misses N x := by
  have hS : Invariant (fun _ => True) := fun _ _ => Iff.rfl
  have eq := cut_equation hS N 0
  rw [gateCount_all,Nat.add_zero,atMost_zero] at eq
  simp only [true_and] at eq
  refine ⟨fun h => eq.mp h.1,fun h => ⟨eq.mpr h,?_⟩⟩
  obtain ⟨xs,hx,hl,_⟩ := gateRepresentatives hS N
  exact ⟨xs,hx,hl.trans (gateCount_all N)⟩

theorem minimal_cut_mono {N M : Nat} (h : Exactly N (fun _ => True) (N-N/2)) (hle : N≤M) :
    Exactly M (fun _ => True) (M-M/2) := by
  rw [minimal_cut_iff] at h ⊢
  intro x hx hm
  apply h x hx
  rintro ⟨a,ha,he,hc⟩
  exact hm ⟨a,Nat.le_trans ha hle,he,hc⟩

/-- A single cut is sufficient if its deleted vertices all lie in
the known component. -/
theorem conjecture_iff_one_cut {N : Nat} (hN : 0<N)
    (hc : ∀ a, 0<a → a≤N → Linked a 1) :
    Conjecture ↔ Exactly N (fun _ => True) (N-N/2) := by
  rw [minimal_cut_iff]
  constructor
  · intro h x hx hm
    exact hm ⟨1,hN,(h x hx).linked hx,.prev (.prev .refl)⟩
  · intro h x hx
    obtain ⟨a,ha,he,_⟩ := Classical.byContradiction (h x hx)
    exact (linked_one_iff hx).mp (he.trans (hc a he.pos.2 ha))

theorem conjecture_iff_cut_counts :
    Conjecture ↔ ∀ N, 0<N → Exactly N (fun _ => True) (N-N/2) := by
  constructor
  · intro h N hN
    exact (conjecture_iff_one_cut hN (fun a ha _ => (h a ha).linked ha)).mp h
  · intro h
    exact (conjecture_iff_one_cut (by decide : 0<1) (by
      intro a ha hle
      rw [show a=1 by omega]
      exact .refl (by decide))).mpr (h 1 (by decide))

/-- Individual components exhibit a single correction term, which
drops from one to zero at their least periodic vertex, if any. -/
theorem component_cut_count {x : Nat} (hx : 0<x) (N : Nat) :
    Exactly N (Linked x) (gateCount N (Linked x) + if Misses N x then 1 else 0) := by
  have hs := component_invariant x
  obtain ⟨ys,hy,hl,hn⟩ := gateRepresentatives hs N
  rw [Exactly,cut_equation hs]
  by_cases hm : Misses N x
  · rw [ite_eq_left hm]
    constructor
    · intro xs he
      cases xs with
      | nil => simp
      | cons a xs =>
        cases xs with
        | nil => simp
        | cons b xs =>
          have ha := he.member a (by simp)
          have hb := he.member b (by simp)
          have e := he.separate a (by simp) b (by simp)
            (tail_zero_iff.mpr (ha.2.1.symm.trans hb.2.1))
          exact False.elim ((List.nodup_cons.mp he.distinct).1 (by simp [e]))
    · obtain ⟨a,ha,hg⟩ := (avoiding_iff hx).mpr hm
      refine ⟨a::ys,⟨List.nodup_cons.mpr ⟨fun h => hn a h hg,hy.distinct⟩,?_,?_⟩,
        by rw [List.length_cons,hl]⟩
      · intro b hb
        rcases List.mem_cons.mp hb with rfl|he
        · exact ⟨hg.above,ha⟩
        · exact hy.member _ he
      · intro b hb c hc ht
        rcases List.mem_cons.mp hb with rfl|eb <;> rcases List.mem_cons.mp hc with rfl|ec
        · rfl
        · exact False.elim (hn _ ec (hg.transfer ht))
        · exact False.elim (hn _ eb (hg.transfer ht.symm))
        · exact hy.separate b eb c ec ht
  · rw [ite_eq_right hm,Nat.add_zero,atMost_zero]
    exact ⟨fun _ _ h => hm (misses_transfer h.1.symm h.2),ys,hy,hl⟩

end Collatz
