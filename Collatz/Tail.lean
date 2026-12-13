import Collatz.Affine

/-!
# Deleting an initial segment of vertices

Keep only triples all of whose vertices are greater than N. A pair
(n, T n) of surviving vertices always belongs to a surviving triple,
since (2n, n, T n) is such a triple.
-/
namespace Collatz

def Survives (N n : Nat) : Prop := N < n ∧ N < step n ∧ N < step (step n)

inductive Tail (N : Nat) : Nat → Nat → Prop where
  | refl {x : Nat} (hx : N < x) : Tail N x x
  | edge {n x y : Nat} (hn : Survives N n) (hx : Member n x) (hy : Member n y) : Tail N x y
  | trans {x y z : Nat} (h : Tail N x y) (g : Tail N y z) : Tail N x z

theorem Survives.above {N n x : Nat} (h : Survives N n) (hx : Member n x) : N < x := by
  rcases hx with rfl | rfl | rfl
  · exact h.1
  · exact h.2.1
  · exact h.2.2

theorem Tail.symm {N x y : Nat} (h : Tail N x y) : Tail N y x := by
  induction h with
  | refl hx => exact .refl hx
  | edge hn hx hy => exact .edge hn hy hx
  | trans _ _ ih jh => exact jh.trans ih

theorem Tail.above {N x y : Nat} (h : Tail N x y) : N < x ∧ N < y := by
  induction h with
  | refl hx => exact ⟨hx,hx⟩
  | edge hn hx hy => exact ⟨hn.above hx,hn.above hy⟩
  | trans _ _ ih jh => exact ⟨ih.1,jh.2⟩

theorem Tail.weaken {N M x y : Nat} (h : Tail N x y) (hle : M ≤ N) : Tail M x y := by
  induction h with
  | refl hx => exact .refl (Nat.lt_of_le_of_lt hle hx)
  | edge hn hx hy =>
    exact .edge ⟨Nat.lt_of_le_of_lt hle hn.1,Nat.lt_of_le_of_lt hle hn.2.1,
      Nat.lt_of_le_of_lt hle hn.2.2⟩ hx hy
  | trans _ _ ih jh => exact ih.trans jh

theorem Tail.linked {N x y : Nat} (h : Tail N x y) : Linked x y := by
  induction h with
  | refl hx => exact .refl (by omega)
  | edge hn hx hy => exact .edge (by have := hn.1; omega) hx hy
  | trans _ _ ih jh => exact ih.trans jh

theorem tail_zero_iff {x y : Nat} : Tail 0 x y ↔ Linked x y := by
  refine ⟨Tail.linked,?_⟩
  intro h
  induction h with
  | refl hx => exact .refl hx
  | edge hn hx hy => exact .edge ⟨hn,step_pos hn,step_pos (step_pos hn)⟩ hx hy
  | trans _ _ ih jh => exact ih.trans jh

theorem tail_step {N x : Nat} (hx : N < x) (hy : N < step x) : Tail N x (step x) := by
  have hn : Survives N (2*x) := by
    unfold Survives
    rw [step_double]
    exact ⟨by omega,hx,hy⟩
  exact .edge hn (.inr (.inl (step_double x).symm)) (.inr (.inr (by rw [step_double])))

theorem tail_double {N x : Nat} (hx : N < x) : Tail N x (2*x) := by
  have h := tail_step (N := N) (x := 2*x) (by omega) (by rwa [step_double])
  rw [step_double] at h
  exact h.symm

theorem tail_scale {N x : Nat} (hx : N < x) (i : Nat) : Tail N x (2^i*x) := by
  induction i with
  | zero => simpa using Tail.refl hx
  | succ i ih =>
    rw [Nat.pow_succ',Nat.mul_assoc]
    exact ih.trans (tail_double ih.above.2)

/-- The exact local condition for a predicate to be constant on each
component of the surviving hypergraph. -/
def TailInvariant (N : Nat) (P : Nat → Prop) : Prop :=
  ∀ n, N < n → N < step n → (P n ↔ P (step n))

theorem Tail.iff_of {N x y : Nat} (h : Tail N x y) {P : Nat → Prop}
    (hp : TailInvariant N P) : P x ↔ P y := by
  have member {n z : Nat} (hn : Survives N n) (hz : Member n z) : P n ↔ P z := by
    rcases hz with rfl | rfl | rfl
    · exact Iff.rfl
    · exact hp _ hn.1 hn.2.1
    · exact (hp _ hn.1 hn.2.1).trans (hp _ hn.2.1 hn.2.2)
  induction h with
  | refl _ => exact Iff.rfl
  | edge hn hx hy => exact (member hn hx).symm.trans (member hn hy)
  | trans _ _ ih jh => exact ih.trans jh

theorem tail_invariant (N x : Nat) : TailInvariant N (Tail N x) :=
  fun _ h₁ h₂ => ⟨fun h => h.trans (tail_step h₁ h₂),fun h => h.trans (tail_step h₁ h₂).symm⟩

/-- A component with a surviving vertex coprime to three. -/
def Rich (N x : Nat) : Prop := ∃ a, Tail N x a ∧ a%3 ≠ 0

def Ray (r y : Nat) : Prop := ∃ j : Nat, y = 2^j*r

theorem Ray.multiple {r y : Nat} (h : Ray r y) (hr : r%3=0) : y%3=0 := by
  obtain ⟨j,rfl⟩ := h
  rw [Nat.mul_mod,hr,Nat.mul_zero]

/-- At a multiple of three there is no odd predecessor. If the step
from r has been deleted, only the chain of doublings remains. -/
theorem ray_iff {N r y : Nat} (hr : N < r) (hu : r%3 = 0) (hs : step r ≤ N) :
    Tail N r y ↔ Ray r y := by
  have inv : TailInvariant N (Ray r) := by
    intro n _ hn
    constructor
    · rintro ⟨j,rfl⟩
      cases j with
      | zero => simp at hn; omega
      | succ j => exact ⟨j,by rw [Nat.pow_succ',Nat.mul_assoc,step_double]⟩
    · intro h
      have he : n = 2*step n := by
        have := h.multiple hu
        unfold step at this ⊢
        split at this <;> rename_i he <;> simp only [he,ite_true,ite_false] <;> omega
      obtain ⟨j,hj⟩ := h
      exact ⟨j+1,by rw [Nat.pow_succ',Nat.mul_assoc,← hj,← he]⟩
  constructor
  · intro h
    exact (h.iff_of inv).mp ⟨0,by simp⟩
  · rintro ⟨j,rfl⟩
    exact tail_scale hr j

/-- Classification of all components containing no unit modulo three.
There are only finitely many possible roots r for a fixed cutoff N. -/
theorem thin_iff {N x : Nat} (hx : N < x) :
    ¬ Rich N x ↔ ∃ r, N < r ∧ r ≤ 2*N ∧ r%3=0 ∧ step r ≤ N ∧ Tail N x r := by
  constructor
  · intro h
    have aux (y : Nat) (hy : Tail N x y) :
        ∃ r, N < r ∧ r ≤ 2*N ∧ r%3=0 ∧ step r ≤ N ∧ Tail N x r := by
      induction y using Nat.strongRecOn with
      | ind y ih =>
        have hp := hy.above.2
        have hm : y%3 = 0 := Classical.byContradiction fun hu => h ⟨y,hy,hu⟩
        have he : y%2 = 0 := by
          by_cases ho : y%2=0
          · exact ho
          have hs : step y = 3*y+1 := by simp [step,ho]
          exact False.elim (h ⟨step y,hy.trans (tail_step hp (by omega)),by omega⟩)
        have hs : step y = y/2 := by simp [step,he]
        by_cases hle : step y ≤ N
        · exact ⟨y,hp,by omega,hm,hle,hy⟩
        · exact ih (step y) (by omega) (hy.trans (tail_step hp (by omega)))
    exact aux x (.refl hx)
  · rintro ⟨r,hr,_,hu,hs,hxr⟩ ⟨a,hxa,ha⟩
    exact ha (((ray_iff hr hu hs).mp (hxr.symm.trans hxa)).multiple hu)

theorem thin_ray {N x : Nat} (hx : N < x) (h : ¬ Rich N x) :
    ∃ r, N < r ∧ r ≤ 2*N ∧ r%3=0 ∧ ∀ y, Tail N x y ↔ Ray r y := by
  obtain ⟨r,hr,hl,hu,hs,hxr⟩ := (thin_iff hx).mp h
  exact ⟨r,hr,hl,hu,fun _ => ⟨fun hy => (ray_iff hr hu hs).mp (hxr.symm.trans hy),
    fun hy => hxr.trans ((ray_iff hr hu hs).mpr hy)⟩⟩

end Collatz
