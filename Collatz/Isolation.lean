import Collatz.Ternary

/-!
# Finite identification and isolation

A single logarithmic radius separates all centers below a given bound.
For a cyclic component, a preliminary ball already gives an upper bound
on all possible matching centers. Combining the two gives isolation.
-/
namespace Collatz

private theorem read_small {x y d : Nat} (h : SamePast (5*d+3) x y)
    (hu : x%3≠0) (hx : x < 3^d) (hy : y < 3^d) : x=y := by
  have he := h.unit_mod hu
  rwa [Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy] at he

/-- Two ternary digits suffice for each group of three binary digits. -/
private theorem bits_to_trits (k : Nat) : 2^k ≤ 3^((2*k+2)/3) := by
  apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
  calc
    _ = (2^3)^k := by rw [← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm k]
    _ ≤ (3^2)^k := Nat.pow_le_pow_left (by decide) _
    _ ≤ _ := by rw [← Nat.pow_mul,← Nat.pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)

/-- After i initial halvings, only k-i bits of the original bound
remain. Two spare trits cover a possible final odd step and rounding. -/
private def precision (k i : Nat) : Nat := (2*(k-i)+2)/3+2

private theorem compare_bounded {k x y : Nat} (hx : x<2^k) (hy : y<2^k)
    (h : ∀ i, i ≤ k → SamePast (5*precision k i+3) (steps i x) (steps i y)) : x=y := by
  induction k generalizing x y with
  | zero => simp at hx hy; omega
  | succ k ih =>
    have h₀ : SamePast (5*precision (k+1) 0+3) x y := h 0 (by omega)
    have h₁ : SamePast (5*precision (k+1) 1+3) (step x) (step y) := h 1 (by omega)
    have hpow : 2^(k+1) ≤ 3^(precision (k+1) 0) := Nat.le_trans (bits_to_trits _)
      (Nat.pow_le_pow_right (by decide) (by unfold precision; omega))
    have h₂ := h₀.mod_three (by omega)
    have h₃ := h₁.mod_three (by omega)
    by_cases hu : x%3≠0
    · exact read_small h₀ hu (by omega) (by omega)
    have parity : x%2=y%2 := by
      unfold step at h₃
      split at h₃ <;> split at h₃ <;> omega
    rcases Nat.mod_two_eq_zero_or_one x with he|ho
    · have ex : step x=x/2 := by simp [step,he]
      have ey : step y=y/2 := by simp [step,← parity,he]
      rw [Nat.pow_succ'] at hx hy
      have reduced (i : Nat) (hi : i≤k) :
          SamePast (5*precision k i+3) (steps i (step x)) (steps i (step y)) := by
        rw [step_steps,step_steps]
        exact (h (i+1) (by omega)).restrict (by unfold precision; omega)
      have := ih (by omega) (by omega) reduced
      omega
    · have ex : step x=3*x+1 := by simp [step,ho]
      have ey : step y=3*y+1 := by simp [step,← parity,ho]
      have hpow' : 3*2^(k+1) ≤ 3^(precision (k+1) 1) := by
        apply Nat.le_trans (Nat.mul_le_mul_left 3 (bits_to_trits (k+1)))
        rw [← Nat.pow_succ']
        exact Nat.pow_le_pow_right (by decide) (by unfold precision; omega)
      have := read_small h₁ (by omega) (by omega) (by omega)
      omega

/-- The radius is linear in the number of binary digits. Only the
size bound on the two candidate labels is supplied. -/
theorem ball_separates {k r x y : Nat} (hx : x<2^k) (hy : y<2^k)
    (hr : (5*k+2)/3+11 ≤ r) (h : SameBall r x y) : x=y := by
  apply compare_bounded hx hy
  intro i hi
  exact h.past_at hx (by omega) (by omega) (by unfold precision; omega)

/-- No two distinct vertices have identical rooted types at all radii. -/
theorem all_balls_equal {x y : Nat} (h : ∀ r, SameBall r x y) : x=y := by
  have hp : x+y < 2^(x+y) := Nat.lt_two_pow_self
  exact ball_separates (k := x+y) (by omega) (by omega) (Nat.le_refl _) (h _)

/-- One finite neighborhood already specifies this center uniquely
among all positive integers. -/
def IsolatedType (x : Nat) : Prop := ∃ r, ∀ y, SameBall r x y → x=y

/-- A vertex has an isolated rooted type exactly when its component
contains a directed cycle. Any finite set of candidate centers can
be reduced to one using ball_separates. -/
theorem isolated_iff_cyclic {x : Nat} (hx : 0<x) : IsolatedType x ↔ Cyclic x := by
  constructor
  · rintro ⟨r,H⟩
    exact (cyclic_iff_bounded_type hx).mpr ⟨r,x,fun y h => Nat.le_of_eq (H y h).symm⟩
  · intro hc
    obtain ⟨r,K,H⟩ := (cyclic_iff_bounded_type hx).mp hc
    refine ⟨r+(5*(x+K)+2)/3+11,?_⟩
    intro y hy
    have hl := H y (hy.restrict (by omega))
    have hp : x+K < 2^(x+K) := Nat.lt_two_pow_self
    exact ball_separates (k := x+K) (by omega) (by omega) (by omega) hy

theorem nonisolated_iff_escapes {x : Nat} (hx : 0<x) : ¬ IsolatedType x ↔ Escapes x := by
  rw [isolated_iff_cyclic hx,← no_repeat_iff_acyclic hx,no_repeat_iff_escapes]

/-- Exact local alternative. Either some rooted ball occurs only here,
or every one occurs arbitrarily far away in every component. -/
theorem neighborhood_dichotomy {x : Nat} (hx : 0<x) :
    IsolatedType x ∨
    (∀ r y K, 0 < y → ∃ z, K < z ∧ Linked y z ∧ SameBall r x z) := by
  by_cases h : IsolatedType x
  · exact .inl h
  · exact .inr fun r _ K hy => escaping_copy hx ((nonisolated_iff_escapes hx).mp h) hy r K

/-- With no other cycles, the remaining global question is isolation
of each vertex by its own finite radius. -/
theorem conjecture_iff_isolation :
    Conjecture ↔ (∀ x, 0<x → IsolatedType x) ∧
      (∀ y, 0<y → Reaches (step y) y → Reaches y 1) := by
  constructor
  · intro h
    exact ⟨fun x hx => (isolated_iff_cyclic hx).mpr
      ⟨1,(h x hx).linked hx,.prev (.prev .refl)⟩,fun y hy _ => h y hy⟩
  · rintro ⟨H,C⟩ x hx
    obtain ⟨y,hy,hc⟩ := (isolated_iff_cyclic hx).mp (H x hx)
    exact (hy.iff_of_invariant reaches_one_invariant).mpr (C y hy.pos.2 hc)

end Collatz
