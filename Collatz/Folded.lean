import Collatz.ClockObstruction

/-!
# Advance the unordered edges instead of their starting labels

Each triangle determines its successor triangle, including the
triply represented edge {1,2,4}. Thus the comparison at time t is
an actual equality of hyperedges. Equality persists forever.
-/
namespace Collatz

def edgeIndex (x : Nat) := if x=2 ∨ x=4 then 1 else x

theorem member_canonical (x : Nat) : Member (edgeIndex x)=Member x := by
  unfold edgeIndex
  split
  · rename_i h
    funext z
    apply propext
    rcases h with rfl|rfl <;> simp [Member,step] <;> grind
  · rfl

theorem equal_index (x y : Nat) : Member x=Member y ↔ edgeIndex x=edgeIndex y := by
  constructor
  · intro he
    by_cases hx : x=0
    · subst x
      have hy : Member 0 y := by rw [he]; exact .inl rfl
      have h : y=0 := by simpa [Member,step] using hy
      rw [h]
    have h : Member (edgeIndex x)=Member (edgeIndex y) := by rw [member_canonical,
      member_canonical,he]
    exact canonical_injective (by unfold edgeIndex; split <;> omega)
      (by unfold edgeIndex; split <;> omega) (by unfold edgeIndex; split <;> omega)
      (by unfold edgeIndex; split <;> omega) (by unfold edgeIndex; split <;> omega) h
  · intro he
    exact (member_canonical x).symm.trans ((congrArg Member he).trans (member_canonical y))

def edgeStep (x : Nat) := if x=1 then 1 else edgeIndex (step x)

theorem edge_step (x : Nat) : edgeStep (edgeIndex x)=edgeIndex (step x) := by
  by_cases h : x=1 ∨ x=2 ∨ x=4
  · rcases h with rfl|rfl|rfl <;> rfl
  · simp [edgeStep,edgeIndex,show x≠1 by omega,show ¬ (x=2 ∨ x=4) by omega]

def face (t x : Nat) := edgeIndex (steps t x)

theorem face_eq_iff (t x y : Nat) :
    face t x=face t y ↔ Member (steps t x)=Member (steps t y) := (equal_index _ _).symm

theorem face_next (t x : Nat) : face (t+1) x=edgeStep (face t x) := by
  rw [face,face,steps,edge_step]

theorem face_persist {x y s t : Nat} (h : face s x=face s y) (hst : s≤t) :
    face t x=face t y := by
  induction t with
  | zero => rwa [show s=0 by omega] at h
  | succ t ih =>
    by_cases e : s=t+1
    · rwa [← e]
    rw [face_next,face_next,ih (by omega)]

def SameFace (x y : Nat) : Prop := ∃ t, face t x=face t y

theorem SameFace.symm {x y : Nat} (h : SameFace x y) : SameFace y x := by
  obtain ⟨_,e⟩ := h
  exact ⟨_,e.symm⟩

theorem SameFace.trans {x y z : Nat} (h : SameFace x y) (g : SameFace y z) :
    SameFace x z := by
  obtain ⟨t,e⟩ := h
  obtain ⟨s,f⟩ := g
  exact ⟨t+s,(face_persist e (by omega)).trans (face_persist f (by omega))⟩

theorem face_cycle (t : Nat) : face t 1=1 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [face_next,ih]; rfl

theorem face_one {n : Nat} : SameFace n 1 ↔ Reaches n 1 := by
  constructor
  · rintro ⟨t,e⟩
    rw [face_cycle,face] at e
    apply (steps_reach t n).trans
    have h : steps t n=1 ∨ steps t n=2 ∨ steps t n=4 := by
      unfold edgeIndex at e; split at e <;> omega
    rcases h with h|h|h <;> rw [h]
    · exact .refl
    · exact .prev .refl
    · exact .prev (.prev .refl)
  · intro h
    obtain ⟨t,e⟩ := h.atTime
    exact ⟨t,by rw [face_cycle,face,e]; rfl⟩

theorem sameFace_iff (x y : Nat) :
    SameFace x y ↔ SameClock x y ∨ Reaches x 1 ∧ Reaches y 1 := by
  constructor
  · rintro ⟨t,he⟩
    by_cases h : steps t x=steps t y
    · exact .inl ⟨_,h⟩
    have e : face t x=1 := by
      unfold face edgeIndex at he ⊢
      split at he <;> split at he <;> split <;> omega
    exact .inr ⟨face_one.mp ⟨t,e.trans (face_cycle t).symm⟩,
      face_one.mp ⟨t,he.symm.trans (e.trans (face_cycle t).symm)⟩⟩
  · rintro (⟨t,e⟩|⟨h,g⟩)
    · exact ⟨t,congrArg edgeIndex e⟩
    · exact (face_one.mpr h).trans (face_one.mpr g).symm

theorem SameFace.linked {x y : Nat} (h : SameFace x y) (hx : 0<x) (hy : 0<y) : Linked x y := by
  rcases (sameFace_iff x y).mp h with e|⟨e,f⟩
  · exact e.linked hx hy
  · exact (e.linked hx).trans (f.linked hy).symm

/-- A single equal-clock disagreement belongs to exactly one of
two classes. The two classes are disjoint. -/
theorem clock_or_face (x y : Nat) : ¬ SameClock x y ↔
    (Reaches x 1 ∧ Reaches y 1 ∧ ¬ SameClock x y) ∨ ¬ SameFace x y := by
  rw [sameFace_iff]
  grind

/-- On the known component, distinct phases are the entire
difference between comparing labels and comparing triples. -/
theorem phase_or_face (x y : Nat) : ¬ SameClock x y ↔
    (∃ i j, Phase i x ∧ Phase j y ∧ i%3≠j%3) ∨ ¬ SameFace x y := by
  constructor
  · intro h
    rcases (clock_or_face x y).mp h with ⟨e,f,_⟩|e
    · have aux {z : Nat} (g : Reaches z 1) : 0<z := by
        obtain ⟨t,ht⟩ := g.atTime
        have := steps_bound t z
        by_cases hz : z=0
        · have h₀ (j) : steps j 0=0 := by
            induction j with
            | zero => rfl
            | succ j ih => rw [steps,ih]; rfl
          rw [hz,h₀] at ht; omega
        · omega
      obtain ⟨i,hi⟩ := (phase_iff (aux e)).mpr e
      obtain ⟨j,hj⟩ := (phase_iff (aux f)).mpr f
      exact .inl ⟨i,j,hi,hj,fun he => h (SameClock.trans hi
        (SameClock.symm ((phase_period he y).mpr hj)))⟩
    · exact .inr e
  · rintro (⟨i,j,hi,hj,hne⟩|h) g
    · exact hne (hi.unique ((g.phases j).mpr hj))
    · exact h ((sameFace_iff _ _).mpr (.inl g))

end Collatz
