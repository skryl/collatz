import Collatz.Ends

/-!
# Every rich surviving component contains continuum many ends

Cut at 2X after placing a block in (X,2X]. Doubling its unit vertices
gives representatives of different rich pieces at the new level.
Repeat the binary case to encode an arbitrary sequence of bits.
-/
namespace Collatz

theorem Rich.many_pieces {N x : Nat} (h : Rich N x) (L : Nat) :
    ∃ M, ∀ X, M≤X → N<2*X ∧ ∃ a, ∀ i, i≤L →
      Gate (2*X) (a+3*i) ∧ (a+3*i)%3=1 ∧ Tail N x (2*(a+3*i)) := by
  obtain ⟨M,H⟩ := h.window (3*L) 3 1 1 (by decide) (by decide)
  refine ⟨M+N+1,?_⟩
  intro X hX
  obtain ⟨k,⟨hl,hu⟩,ht⟩ := H X (by omega)
  refine ⟨by omega,1+3*k,?_⟩
  intro i hi
  have hh := ht (3*i) (by omega)
  exact ⟨⟨by omega,by omega⟩,by omega,hh.trans (tail_double hh.above.2)⟩

private structure Node where
  level : Nat
  center : Nat
  above : level<center
  unit : center%3≠0

private def Split (u : Node) (p : Bool → Node) : Prop :=
  (∀ b, u.level < (p b).level ∧ Tail u.level u.center (p b).center) ∧
  (p false).level = (p true).level ∧
  ¬ Tail (p false).level (p false).center (p true).center

private theorem split_node (u : Node) : ∃ p, Split u p := by
  have h : Rich u.level u.center := ⟨_,.refl u.above,u.unit⟩
  obtain ⟨M,H⟩ := h.many_pieces 1
  obtain ⟨hl,a,ha⟩ := H M (Nat.le_refl _)
  obtain ⟨h₀,e₀,t₀⟩ := ha 0 (by decide)
  obtain ⟨h₁,e₁,t₁⟩ := ha 1 (by decide)
  let v : Node := ⟨2*M,_,h₀.2,by omega⟩
  let w : Node := ⟨2*M,_,h₁.2,by omega⟩
  refine ⟨fun b => if b then w else v,?_,rfl,?_⟩
  · intro b
    cases b
    · exact ⟨hl,t₀⟩
    · exact ⟨hl,t₁⟩
  · intro hh
    have e := (gate_components h₀ h₁).mp hh
    omega

private noncomputable def child (u : Node) := Classical.choose (split_node u)
private theorem children (u : Node) : Split u (child u) := Classical.choose_spec (split_node u)

private noncomputable def along (u : Node) (s : Nat → Bool) : Nat → Node
  | 0 => u
  | i+1 => child (along u s i) (s i)

private theorem depth (u : Node) (s : Nat → Bool) (i : Nat) : i ≤ (along u s i).level := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih => exact Nat.lt_of_le_of_lt ih ((children _).1 (s i)).1

private theorem descend (u : Node) (s : Nat → Bool) {i j : Nat} (hle : i ≤ j) :
    (along u s i).level ≤ (along u s j).level ∧
    Tail (along u s i).level (along u s i).center (along u s j).center := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction k with
  | zero => exact ⟨Nat.le_refl _,.refl (along u s i).above⟩
  | succ k ih =>
    obtain ⟨hl,ht⟩ := (children (along u s (i+k))).1 (s (i+k))
    exact ⟨Nat.le_trans ih.1 (Nat.le_of_lt hl),ih.2.trans (ht.weaken ih.1)⟩

private noncomputable def fromBits {x : Nat} (u : Node) (h : Linked x u.center)
    (s : Nat → Bool) : GraphEnd x where
  region N y := Tail N (along u s N).center y
  level N := ⟨_,Nat.lt_of_le_of_lt (depth u s N) (along u s N).above,fun _ => Iff.rfl⟩
  nested := fun hle hh => ((descend u s hle).2.weaken (depth _ _ _)).trans (hh.weaken hle)
  base := tail_zero_iff.mpr h.symm

private theorem visits {x : Nat} (u : Node) (h : Linked x u.center) (s : Nat → Bool) (i : Nat) :
    (fromBits u h s).region (along u s i).level (along u s i).center :=
  (descend u s (depth u s i)).2.symm

private theorem unique_choice {x : Nat} {E : GraphEnd x} (u : Node) (i j : Bool)
    (hi : E.region (child u i).level (child u i).center)
    (hj : E.region (child u j).level (child u j).center) : i=j := by
  obtain ⟨_,he,hn⟩ := children u
  cases i <;> cases j
  · rfl
  · rw [← he] at hj
    exact False.elim (hn (GraphEnd.connected hi hj))
  · rw [← he] at hi
    exact False.elim (hn (GraphEnd.connected hj hi))
  · rfl

private theorem inject_bits {x : Nat} (u : Node) (h : Linked x u.center) :
    Function.Injective (fromBits u h) := by
  intro s t he
  have bit (i : Nat) (hi : along u s i = along u t i) : s i=t i := by
    have hs := visits u h s (i+1)
    rw [he,along,hi] at hs
    have ht := visits u h t (i+1)
    rw [along] at ht
    exact unique_choice _ _ _ hs ht
  have equal (i : Nat) : along u s i = along u t i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [along,along,bit i ih,ih]
  exact funext (fun i => bit i (equal i))

/-- Even after prescribing one rich piece of an original component,
there are as many nonisolated ends in it as infinite binary sequences. -/
theorem rich_ends {N x y : Nat} (hxy : Linked x y) (hy : Rich N y) :
    ∃ F : (Nat → Bool) → GraphEnd x, Function.Injective F ∧
      ∀ s, (F s).region N y ∧ ¬ (F s).Isolated := by
  obtain ⟨a,ha,hu⟩ := hy
  let u : Node := ⟨N,a,ha.above.2,hu⟩
  have hx : Linked x u.center := hxy.trans ha.linked
  refine ⟨fromBits u hx,inject_bits u hx,?_⟩
  intro s
  refine ⟨GraphEnd.move (visits u hx s 0) ha.symm,(all_rich_iff _).mp ?_⟩
  intro M
  exact ⟨(along u s M).center,.refl (Nat.lt_of_le_of_lt (depth u s M)
    (along u s M).above),(along u s M).unit⟩

theorem component_ends {x : Nat} (hx : 0<x) :
    ∃ F : (Nat → Bool) → GraphEnd x, Function.Injective F ∧ ∀ s, ¬ (F s).Isolated := by
  obtain ⟨F,hi,H⟩ := rich_ends (.refl hx) (rich_zero hx)
  exact ⟨F,hi,fun s => (H s).2⟩

open scoped Classical

/-- The reverse injection codes the two natural arguments of region
by the unique factorization into a power of two and an odd part. -/
noncomputable def endCode {x : Nat} (E : GraphEnd x) (k : Nat) : Bool :=
  decide (∃ i a, k=2^i*(2*a+1) ∧ E.region i a)

theorem endCode_injective {x : Nat} : Function.Injective (@endCode x) := by
  intro E F h
  apply ends_equal
  intro N
  obtain ⟨a,ha⟩ := E.choose_level N
  have he : endCode E (2^N*(2*a+1))=true := decide_eq_true ⟨N,a,rfl,ha⟩
  rw [h] at he
  obtain ⟨i,b,hb,hmem⟩ := of_decide_eq_true he
  have ho := odd_part (by omega) (by omega) hb
  have heq : a=b := by omega
  subst b
  have hn := (Nat.pow_right_inj (by decide : 1<2)).mp
    (Nat.mul_right_cancel (by omega : 0<2*a+1) hb)
  subst i
  exact ⟨a,ha,hmem⟩

end Collatz
