import Collatz.PhaseJoin
import Collatz.MeanLanding
import Collatz.ClockApplication

/-!
# Landings and intersections with two clocks
-/

namespace Collatz.Intersection

open Finset Filter Topology Clock Mean Function
open scoped Classical

/-- Either the ordinary or the shortcut clock. -/
def Allowed (f : ℕ → ℕ) : Prop := f = shortcut ∨ f = collatz

/-- Entry into the low set by an inclusive deadline. -/
def Enter (f : ℕ → ℕ) (R k n : ℕ) : Prop := ∃ i ≤ k, f^[i] n ≤ 2^R

/-- Meeting, allowing the two maps and their two deadlines to differ. -/
def Intersect (f g : ℕ → ℕ) (k l x y : ℕ) : Prop :=
  ∃ i ≤ k, ∃ j ≤ l, f^[i] x = g^[j] y

def Lands (R n : ℕ) : Prop := ∃ i, shortcut^[i] n ≤ 2^R

noncomputable def firstIndex (R n : ℕ) : ℕ :=
  if h : Lands R n then Nat.find (show ∃ i, shortcut^[i] n ≤ 2^R from h) else 0

noncomputable def first (R n : ℕ) : ℕ :=
  if Lands R n then shortcut^[firstIndex R n] n else 0

theorem first_hit {R n : ℕ} (h : Lands R n) : Descent.FirstHit R n (firstIndex R n) := by
  unfold firstIndex
  rw [dite_eq_left h]
  have hh : ∃ i, shortcut^[i] n ≤ 2^R := h
  exact ⟨Nat.find_spec hh,fun j hj => lt_of_not_ge (Nat.find_min hh hj)⟩

theorem first_eq {R n i : ℕ} (h : Descent.FirstHit R n i) :
    first R n = shortcut^[i] n := by
  have hm : Lands R n := ⟨i,h.1⟩
  have hi : firstIndex R n = i := by
    have ht := first_hit hm
    exact le_antisymm (le_of_not_gt fun ha => (ht.2 i ha).not_ge h.1)
      (le_of_not_gt fun ha => (h.2 _ ha).not_ge ht.1)
  rw [first,ite_eq_left hm,hi]

end Collatz.Intersection
