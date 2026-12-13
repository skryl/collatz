import Collatz.TailWindows

/-!
# Testing a component label with a digit rule

Split a set of permitted indices by the predicted bit. In one of the
two cells there are long intervals with bounded gaps at every scale.
The actual label can be forced throughout a block there by choosing
a component of the opposite color.
-/
namespace Collatz

theorem frequent_all : FrequentIntervals (fun _ => True) :=
  ⟨0,1,by decide,fun X _ => ⟨X,Nat.le_refl _,by simp,
    fun i _ => ⟨X+i,Nat.le_refl _,Nat.le_refl _,trivial⟩⟩⟩

theorem automatic_all (b : Nat) : EventuallyAutomatic b (fun _ => True) :=
  ⟨1,0,fun _ => 0,fun _ _ => 0,fun _ => True,fun _ _ _ _ => rfl,fun _ _ => Iff.rfl⟩

theorem EventuallyAutomatic.compl {b : Nat} {P : Nat → Prop}
    (h : EventuallyAutomatic b P) : EventuallyAutomatic b (fun k => ¬ P k) := by
  obtain ⟨q,N,s,n,a,m,o⟩ := h
  exact ⟨q,N,s,n,fun i => ¬ a i,m,fun k hk => not_congr (o k hk)⟩

theorem EventuallyAutomatic.inter {b : Nat} {A P : Nat → Prop}
    (h : EventuallyAutomatic b A) (g : EventuallyAutomatic b P) :
    EventuallyAutomatic b (fun k => A k ∧ P k) := by
  obtain ⟨q,N,s,n,a,m,o⟩ := h
  obtain ⟨p,M,s',n',a',m',o'⟩ := g
  have hp : 0<p := Nat.lt_of_le_of_lt (Nat.zero_le _) (s' 0).isLt
  let join := fun (i : Fin q) (j : Fin p) =>
    (⟨i.val*p+j.val,by
      have h₁ := Nat.mul_le_mul_right p i.isLt
      rw [Nat.succ_mul] at h₁
      omega⟩ : Fin (q*p))
  let left := fun (z : Fin (q*p)) =>
    (⟨z.val/p,(Nat.div_lt_iff_lt_mul hp).mpr z.isLt⟩ : Fin q)
  let right := fun (z : Fin (q*p)) => (⟨z.val%p,Nat.mod_lt _ hp⟩ : Fin p)
  have e₁ (i : Fin q) (j : Fin p) : left (join i j) = i := by
    apply Fin.ext
    change (i.val*p+j.val)/p=i.val
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ hp,Nat.div_eq_of_lt j.isLt,Nat.zero_add]
  have e₂ (i : Fin q) (j : Fin p) : right (join i j) = j := by
    apply Fin.ext
    change (i.val*p+j.val)%p=j.val
    rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt j.isLt]
  refine ⟨q*p,N+M,fun k => join (s k) (s' k),
    fun z d => join (n (left z) d) (n' (right z) d),fun z => a (left z) ∧ a' (right z),?_,?_⟩
  · intro k hk d hd
    simp only [m k hk d hd,m' k hk d hd,e₁,e₂]
  · intro k hk
    simp only [e₁,e₂,o k (by omega),o' k (by omega)]

open scoped Classical

private theorem partition_count (A P : Nat → Prop) (X : Nat) :
    tally A 0 X = tally (fun k => A k ∧ P k) 0 X +
      tally (fun k => A k ∧ ¬ P k) 0 X := by
  unfold tally
  induction List.range' 0 X with
  | nil => rfl
  | cons k ks ih =>
    by_cases ha : A k <;> by_cases hp : P k <;> simp [ha,hp,ih] <;> omega

theorem UpperDensity.split {A : Nat → Prop} (h : UpperDensity A) (P : Nat → Prop) :
    UpperDensity (fun k => A k ∧ P k) ∨ UpperDensity (fun k => A k ∧ ¬ P k) := by
  obtain ⟨d,hd,H⟩ := h
  have thin {Q : Nat → Prop} (hn : ¬ UpperDensity Q) :
      ∃ M, ∀ X, M ≤ X → (2*d)*tally Q 0 X < X := by
    obtain ⟨N,hN⟩ := Classical.not_forall.mp
      (show ¬ ∀ N, ∃ X, N ≤ X ∧ X ≤ (2*d)*tally Q 0 X from fun hh => hn ⟨2*d,by omega,hh⟩)
    exact ⟨N,fun X hX => Nat.lt_of_not_ge fun he => hN ⟨X,hX,he⟩⟩
  apply Classical.byContradiction
  intro hn
  obtain ⟨M,hM⟩ := thin (fun e => hn (.inl e))
  obtain ⟨N,hN⟩ := thin (fun e => hn (.inr e))
  obtain ⟨X,hX,hh⟩ := H (M+N)
  have ha := hM X (by omega)
  have hb := hN X (by omega)
  rw [Nat.mul_assoc] at ha hb
  rw [partition_count A P,Nat.mul_add] at hh
  omega

/-- One predicted bit is compared with every position in the block.
The case L=0 is ordinary pointwise prediction. -/
def BlockError (A P S : Nat → Prop) (L m r k : Nat) : Prop :=
  0<k ∧ A k ∧ ∀ i, i≤L → (S (r+m*k+i) ↔ ¬ P k)

theorem predicted_cell {A P : Nat → Prop} {b : Nat} (hb : 1<b)
    (ha : EventuallyAutomatic b A) (hd : UpperDensity A) (hp : EventuallyAutomatic b P) :
    FrequentIntervals (fun k => A k ∧ P k) ∨ FrequentIntervals (fun k => A k ∧ ¬ P k) :=
  (hd.split P).imp (automatic_frequent hb (ha.inter hp))
    (automatic_frequent hb (ha.inter hp.compl))

theorem prediction_errors {A P S : Nat → Prop} {b N x y : Nat} (hb : 1<b)
    (ha : EventuallyAutomatic b A) (hd : UpperDensity A) (hp : EventuallyAutomatic b P)
    (hs : TailInvariant N S) (hx : Rich N x) (hy : Rich N y) (hsx : S x) (hsy : ¬ S y)
    (L m r : Nat) (hm : 0<m) :
    ∃ W M, ∀ X, M ≤ X → ∃ k, X<k ∧ k≤W*X ∧ BlockError A P S L m r k := by
  rcases predicted_cell hb ha hd hp with h|h
  · obtain ⟨W,M,H⟩ := hy.sample h L m r hm
    refine ⟨W,M,?_⟩
    intro X hX
    obtain ⟨k,⟨hl,hu,hA,hP⟩,he⟩ := H X hX
    exact ⟨k,hl,hu,by omega,hA,fun i hi =>
      iff_of_false (fun e => hsy (((he i hi).iff_of hs).mpr e)) (fun e => e hP)⟩
  · obtain ⟨W,M,H⟩ := hx.sample h L m r hm
    refine ⟨W,M,?_⟩
    intro X hX
    obtain ⟨k,⟨hl,hu,hA,hP⟩,he⟩ := H X hX
    exact ⟨k,hl,hu,by omega,hA,fun i hi => iff_of_true (((he i hi).iff_of hs).mp hsx) hP⟩

end Collatz
