import Collatz.Tail
import Collatz.Branching

/-!
# Targets whose entire predecessor set survives

Between a fixed start and a fixed endpoint only finitely many vertices
are possible, even when the endpoint lies on a cycle. This observation
lets us avoid all the deleted starts at once.
-/

namespace Collatz

theorem Reaches.atTime {x y : Nat} (h : Reaches x y) : ∃ t, steps t x = y := by
  induction h with
  | refl => exact ⟨0,rfl⟩
  | @prev x _ _ ih =>
    obtain ⟨t,ht⟩ := ih
    exact ⟨1+t,by rw [steps_add]; exact ht⟩

theorem Reaches.of_eq {x y t : Nat} (he : steps t x = y) : Reaches x y :=
  he ▸ steps_reach t x

private theorem prefix_bound (x n : Nat) : ∃ B, ∀ i, i ≤ n → steps i x ≤ B := by
  induction n with
  | zero => exact ⟨x,by intro i hi; rw [show i=0 by omega]; exact Nat.le_refl _⟩
  | succ n ih =>
    obtain ⟨B,h⟩ := ih
    refine ⟨B+steps (n+1) x,?_⟩
    intro i hi
    by_cases he : i=n+1
    · rw [he]; omega
    · exact Nat.le_trans (h _ (by omega)) (Nat.le_add_right _ _)

private theorem loop_bound {a : Nat} (h : Reaches (step a) a) :
    ∃ B, ∀ y, Reaches a y → y ≤ B := by
  obtain ⟨t,ht⟩ := h.atTime
  have he : steps (1+t) a = a := by rw [steps_add]; exact ht
  obtain ⟨B,hB⟩ := prefix_bound a t
  refine ⟨B,?_⟩
  intro y hy
  obtain ⟨n,rfl⟩ := hy.atTime
  clear hy
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n ≤ t
    · exact hB n hn
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 1+t ≤ n by omega)
    rw [steps_add,he]
    exact ih j (by omega)

/-- An interval in the reachability preorder has a finite upper bound.
Neither the start nor the endpoint is assumed to converge. -/
theorem reach_interval_bound (x a : Nat) :
    ∃ B, ∀ y, Reaches x y → Reaches y a → y ≤ B := by
  by_cases h : Reaches x a
  · induction h with
    | @refl a =>
      by_cases hc : Reaches (step a) a
      · obtain ⟨B,hB⟩ := loop_bound hc
        exact ⟨B,fun y hy _ => hB y hy⟩
      · refine ⟨a,?_⟩
        intro y hy hya
        cases hy with
        | refl => exact Nat.le_refl _
        | prev h => exact False.elim (hc (h.trans hya))
    | @prev x _ _ ih =>
      obtain ⟨B,hB⟩ := ih
      refine ⟨x+B,?_⟩
      intro y hy hya
      cases hy with
      | refl => omega
      | prev h => exact Nat.le_trans (hB _ h hya) (Nat.le_add_left _ _)
  · exact ⟨0,fun _ h₁ h₂ => False.elim (h (h₁.trans h₂))⟩

private theorem deleted_bound (N a : Nat) :
    ∃ B, ∀ x, x ≤ N → ∀ y, Reaches x y → Reaches y a → y ≤ B := by
  induction N with
  | zero =>
    obtain ⟨B,hB⟩ := reach_interval_bound 0 a
    exact ⟨B,by intro x hx; rwa [show x=0 by omega]⟩
  | succ N ih =>
    obtain ⟨B,hB⟩ := ih
    obtain ⟨C,hC⟩ := reach_interval_bound (N+1) a
    refine ⟨B+C,?_⟩
    intro x hx y hy hya
    by_cases he : x=N+1
    · subst x; exact Nat.le_trans (hC _ hy hya) (Nat.le_add_left _ _)
    · exact Nat.le_trans (hB x (by omega) y hy hya) (Nat.le_add_right _ _)

/-- No deleted vertex reaches the target. -/
def Safe (N a : Nat) : Prop := ∀ x, x ≤ N → ¬ Reaches x a

theorem Safe.above {N a : Nat} (h : Safe N a) : N < a :=
  Nat.lt_of_not_ge (fun he => h a he .refl)

theorem Safe.pull {N a x : Nat} (h : Safe N a) (hx : Reaches x a) : Safe N x :=
  fun i hi hix => h i hi (hix.trans hx)

theorem Safe.tail {N a x : Nat} (h : Safe N a) (hx : Reaches x a) : Tail N x a := by
  induction hx with
  | refl => exact .refl h.above
  | prev g ih => exact (tail_step (h.pull (.prev g)).above (h.pull g).above).trans (ih h)

/-- There are arbitrarily large safe odd unit predecessors, even if
the parent lies on a cycle. -/
theorem safe_child {N a r : Nat} (ha : N < a) (hu : a%3 ≠ 0)
    (hr : r=1 ∨ r=2) (M : Nat) :
    ∃ b, M < b ∧ b%2=1 ∧ b%3=r ∧ Safe N b ∧ Tail N a b ∧
      ∃ j, 3*b+1 = 2^j*a := by
  obtain ⟨B,hB⟩ := deleted_bound N a
  obtain ⟨b,hb,ho,he,j,hj⟩ := far_child hu hr (B+M+N)
  have hs : step b=2^j*a := by simp [step,ho,hj]
  have hba : Reaches b a := .prev (by rw [hs]; exact Reaches.of_eq (steps_halve j a))
  have ht := tail_scale ha j
  rw [← hs] at ht
  refine ⟨b,by omega,ho,he,?_,ht.trans (tail_step (by omega : N < b) ht.above.2).symm,j,hj⟩
  intro x hx hxb
  have := hB x hx b hxb hba
  omega

/-- One safe endpoint is enough to import any theorem about the full
set of its predecessors into this surviving component. -/
theorem Rich.target {N x : Nat} (h : Rich N x) :
    ∃ a, a%2=1 ∧ a%3=1 ∧ Safe N a ∧ Tail N x a := by
  obtain ⟨a,hxa,hu⟩ := h
  obtain ⟨b,_,ho,hb,hs,ht,_⟩ := safe_child hxa.above.2 hu (.inl rfl) 0
  exact ⟨b,ho,hb,hs,hxa.trans ht⟩

theorem rich_zero {x : Nat} (hx : 0 < x) : Rich 0 x := by
  obtain ⟨a,hxa,h3⟩ := component_mod hx 3 1 (by decide)
  exact ⟨a,tail_zero_iff.mpr hxa,by omega⟩

end Collatz
