import Std

/-! The unordered hyperedge indexed by n is {n, step n, step (step n)}.
We use natural numbers with explicit positivity guards, so zero is never a vertex. -/
namespace Collatz

def step (n : Nat) : Nat := if n % 2 = 0 then n / 2 else 3*n + 1

theorem step_pos {n : Nat} (hn : 0 < n) : 0 < step n := by
  unfold step
  split <;> omega

def Member (n x : Nat) : Prop := x = n ∨ x = step n ∨ x = step (step n)

theorem Member.pos {n x : Nat} (h : Member n x) (hn : 0 < n) : 0 < x := by
  rcases h with rfl | rfl | rfl
  · exact hn
  · exact step_pos hn
  · exact step_pos (step_pos hn)

/-- A finite chain of incident hyperedges. -/
inductive Linked : Nat → Nat → Prop where
  | refl {x : Nat} (hx : 0 < x) : Linked x x
  | edge {n x y : Nat} (hn : 0 < n) (hx : Member n x) (hy : Member n y) : Linked x y
  | trans {x y z : Nat} (hxy : Linked x y) (hyz : Linked y z) : Linked x z

theorem Linked.symm {x y : Nat} (h : Linked x y) : Linked y x := by
  induction h with
  | refl hx => exact .refl hx
  | edge hn hx hy => exact .edge hn hy hx
  | trans _ _ ih jh => exact jh.trans ih

theorem Linked.pos {x y : Nat} (h : Linked x y) : 0 < x ∧ 0 < y := by
  induction h with
  | refl hx => exact ⟨hx, hx⟩
  | edge hn hx hy => exact ⟨hx.pos hn, hy.pos hn⟩
  | trans _ _ ih jh => exact ⟨ih.1, jh.2⟩

theorem linked_step {n : Nat} (hn : 0 < n) : Linked n (step n) :=
  .edge hn (.inl rfl) (.inr (.inl rfl))

theorem linked_double {n : Nat} (hn : 0 < n) : Linked n (2*n) := by
  have h := (linked_step (n := 2*n) (by omega)).symm
  rw [show step (2*n) = n by simp [step]] at h
  exact h

theorem linked_odd {n : Nat} (hn : n % 2 = 1) : Linked n (3*n+1) := by
  simpa [step, hn] using linked_step (n := n) (by omega)

/-- A union of whole components, expressed by a local condition. -/
def Invariant (P : Nat → Prop) : Prop := ∀ n, 0 < n → (P n ↔ P (step n))

theorem Member.iff_of_invariant {n x : Nat} (hx : Member n x) (hn : 0 < n)
    {P : Nat → Prop} (hP : Invariant P) : P n ↔ P x := by
  rcases hx with rfl | rfl | rfl
  · exact Iff.rfl
  · exact hP _ hn
  · exact (hP _ hn).trans (hP _ (step_pos hn))

theorem Linked.iff_of_invariant {x y : Nat} (h : Linked x y)
    {P : Nat → Prop} (hP : Invariant P) : P x ↔ P y := by
  induction h with
  | refl _ => exact Iff.rfl
  | edge hn hx hy => exact (hx.iff_of_invariant hn hP).symm.trans (hy.iff_of_invariant hn hP)
  | trans _ _ ih jh => exact ih.trans jh

def Connected : Prop := ∀ x y : Nat, 0 < x → 0 < y → Linked x y

end Collatz
