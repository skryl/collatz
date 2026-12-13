import Collatz.Champions
import Collatz.Rigidity
import Collatz.Multiplicity

/-!
# Undoing the shortcut without reading the labels

Compare two children by the sizes of their inverse levels. Prefer
the smaller count if they differ at level one, and the larger count
if the first difference is later. This selects the ordinary even
predecessor. One can then put the omitted halving back into every
odd arrow and recover the ordinary three-node hypergraph.
-/
namespace Collatz

def Preferred (x y : Nat) : Prop :=
  ∃ k, 0<k ∧ (∀ i, i<k → levelSize i x=levelSize i y) ∧
    if k=1 then levelSize k x<levelSize k y else levelSize k y<levelSize k x

theorem Preferred.asymm {x y : Nat} (h : Preferred x y) : ¬ Preferred y x := by
  obtain ⟨k,_,hk,he⟩ := h
  rintro ⟨j,_,hj,hf⟩
  rcases Nat.lt_trichotomy k j with hl|hl|hl
  · have := hj k hl
    split at he <;> omega
  · subst j
    split at he <;> split at hf <;> omega
  · have := hk j hl
    split at hf <;> omega

theorem preferred_double {n : Nat} (hn : n%3=2) : Preferred (2*n) (oddChild n) := by
  obtain ⟨hd,he⟩ := first_split hn
  refine ⟨_,hd.1,hd.2.1,?_⟩
  by_cases h₈ : n%9=8
  · rw [ite_eq_left h₈] at he
    rw [ite_eq_left (show splitDepth n=1 by simp [splitDepth,h₈])]
    omega
  · have hp : splitDepth n ≠ 1 := by
      obtain ⟨u,hu,h⟩ := order3_spec (by omega : 0<4*n+1)
      rw [splitDepth,ite_eq_right h₈]
      intro heq
      rw [show order3 (4*n+1)=0 by omega,Nat.pow_zero,Nat.one_mul] at h
      omega
    rw [ite_eq_right h₈] at he
    rw [ite_eq_right hp]
    omega

/-- The predicate uses only the shortcut relation and the
cardinalities of finite inverse images. -/
def Doubled (n x : Nat) : Prop :=
  short x=n ∧ ∀ y, short y=n → x≠y → Preferred x y

theorem doubled_iff (n x : Nat) : Doubled n x ↔ x=2*n := by
  constructor
  · rintro ⟨hx,h⟩
    rcases (short_inverse_iff n x).mp hx with he|⟨hn,rfl⟩
    · exact he
    · apply Classical.byContradiction
      intro he
      exact (preferred_double hn).asymm (h _ ((short_inverse_iff _ _).mpr (.inl rfl)) he)
  · rintro rfl
    refine ⟨(short_inverse_iff _ _).mpr (.inl rfl),?_⟩
    intro y hy hne
    rcases (short_inverse_iff n y).mp hy with he|⟨hn,rfl⟩
    · exact False.elim (hne he.symm)
    · exact preferred_double hn

def Restored (x y : Nat) : Prop :=
  (Doubled (short x) x ∧ short x=y) ∨ (¬ Doubled (short x) x ∧ Doubled (short x) y)

theorem restored_iff (x y : Nat) : Restored x y ↔ step x=y := by
  simp only [Restored,doubled_iff]
  unfold short step
  split <;> omega

theorem restored_points {x y : Nat} (hx : 0<x) : Restored x y ↔ Points x y := by
  rw [restored_iff,points_iff]
  simp [hx]

/-- A permutation commuting with the shortcut on natural numbers.
Zero, the sole fixed point, provides the isolated placeholder. -/
structure ShortSymmetry (f : Nat → Nat) : Prop where
  inj : Function.Injective f
  onto : Function.Surjective f
  commutes : ∀ x, short (f x)=f (short x)

theorem ShortSymmetry.iterate {f : Nat → Nat} (h : ShortSymmetry f) (k x : Nat) :
    digitEnd k (f x)=f (digitEnd k x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [digitEnd,digitEnd,ih,h.commutes]

theorem ShortSymmetry.sizes {f : Nat → Nat} (h : ShortSymmetry f) (k x : Nat) :
    levelSize k (f x)=levelSize k x := by
  have hd := map_distinct (f := f) (inverse_distinct k x) (fun _ _ _ _ e => h.inj e)
  have he : ∀ z, z∈(inverseLevel k x).map f ↔ digitEnd k z=f x := by
    intro z
    rw [List.mem_map]
    constructor
    · rintro ⟨y,hy,rfl⟩
      rw [h.iterate,(mem_inverseLevel _ _ _).mp hy]
    · intro e
      obtain ⟨y,rfl⟩ := h.onto z
      rw [h.iterate] at e
      exact ⟨y,(mem_inverseLevel _ _ _).mpr (h.inj e),rfl⟩
  rw [← levelSize_card hd he,List.length_map]
  rfl

theorem ShortSymmetry.doubles {f : Nat → Nat} (h : ShortSymmetry f) (n : Nat) :
    f (2*n)=2*f n := by
  apply (doubled_iff _ _).mp
  have d := (doubled_iff n (2*n)).mpr rfl
  refine ⟨by rw [h.commutes,d.1],?_⟩
  intro z hz he
  obtain ⟨y,rfl⟩ := h.onto z
  rw [h.commutes] at hz
  simpa only [Preferred,h.sizes] using d.2 y (h.inj hz) (fun e => he (congrArg f e))

theorem ShortSymmetry.ordinary {f : Nat → Nat} (h : ShortSymmetry f) (x : Nat) :
    step (f x)=f (step x) := by
  apply (restored_iff _ _).mp
  have he := (restored_iff x (step x)).mpr rfl
  simp only [Restored,doubled_iff,h.commutes,← h.doubles] at he ⊢
  rcases he with ⟨ha,hb⟩|⟨ha,hb⟩
  · exact .inl ⟨congrArg f ha,congrArg f hb⟩
  · exact .inr ⟨fun e => ha (h.inj e),congrArg f hb⟩

theorem ShortSymmetry.zero {f : Nat → Nat} (h : ShortSymmetry f) : f 0=0 := by
  have e : f 0=2*f 0 := h.doubles 0
  omega

theorem ShortSymmetry.relabel {f : Nat → Nat} (h : ShortSymmetry f) : Relabel f := by
  have hp (x) : 0<f x ↔ 0<x := by
    have he : f x=0 ↔ x=0 :=
      ⟨fun e => h.inj (e.trans h.zero.symm),fun e => e.symm ▸ h.zero⟩
    omega
  have eq (x y) : f x=f y ↔ x=y := ⟨fun e => h.inj e,congrArg f⟩
  have mem (n x) : Member (f n) (f x) ↔ Member n x := by
    simp only [Member,h.ordinary,eq]
  refine ⟨h.inj,h.onto,fun x y z => ?_⟩
  simp only [Triple,ne_eq,eq]
  constructor
  · rintro ⟨a,b,c,n,hn,hx,hy,hz⟩
    obtain ⟨m,rfl⟩ := h.onto n
    exact ⟨a,b,c,m,(hp _).mp hn,(mem _ _).mp hx,(mem _ _).mp hy,(mem _ _).mp hz⟩
  · rintro ⟨a,b,c,n,hn,hx,hy,hz⟩
    exact ⟨a,b,c,f n,(hp _).mpr hn,(mem _ _).mpr hx,(mem _ _).mpr hy,(mem _ _).mpr hz⟩

theorem shortcut_rigidity {f : Nat → Nat} (h : ShortSymmetry f) (n : Nat) : f n=n :=
  triple_rigidity h.relabel n

end Collatz
