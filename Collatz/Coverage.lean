import Collatz.Progressions
import Collatz.Connectivity

namespace Collatz

/-- Apply the ordinary Collatz map exactly j times. -/
def steps : Nat → Nat → Nat
  | 0, y => y
  | j+1, y => step (steps j y)

theorem steps_reach (j y : Nat) : Reaches y (steps j y) := by
  induction j with
  | zero => exact .refl
  | succ j ih => exact ih.trans (.prev .refl)

theorem steps_bound (j y : Nat) : y ≤ 2^j * steps j y := by
  induction j with
  | zero => simp [steps]
  | succ j ih =>
    rw [steps, Nat.pow_succ, Nat.mul_assoc]
    apply Nat.le_trans ih
    apply Nat.mul_le_mul_left
    unfold step
    split <;> omega

/-- Failure of a set S to cover n by time b. -/
private def Miss (S : Nat → Prop) (b n : Nat) : Prop :=
  ¬ ∃ y, 0 < y ∧ S y ∧ ∃ j, j ≤ b ∧ steps j y = n

private theorem miss_barrier (S : Nat → Prop) : Barrier (Miss S) where
  weaken := by
    rintro a b n hab h ⟨y, hy, hs, j, hj, he⟩
    exact h ⟨y, hy, hs, j, Nat.le_trans hj hab, he⟩
  prev := by
    rintro b n _ h ⟨y, hy, hs, j, hj, he⟩
    exact h ⟨y, hy, hs, j+1, Nat.succ_le_succ hj, congrArg step he⟩

/-- A single finite depth bound works for *all* targets not divisible by
three. The start may vary, but it must lie in the prescribed class. -/
theorem uniform_residue (m r : Nat) (hm : 0 < m) :
    ∃ B, ∀ x : Nat, x % 3 ≠ 0 →
      ∃ y, 0 < y ∧ y % m = r % m ∧ ∃ j, j ≤ B ∧ steps j y = x := by
  let S := fun y => y % m = r % m
  apply Classical.byContradiction
  intro hn
  have h (B : Nat) : ∃ x, x % 3 ≠ 0 ∧ Miss S B x := by
    obtain ⟨x, hx⟩ := Classical.not_forall.mp (fun H => hn ⟨B, H⟩)
    exact ⟨x, Classical.byContradiction fun hn3 => hx fun h3 => False.elim (hn3 h3),
      fun hit => hx fun _ => hit⟩
  obtain ⟨y, hy, hmiss, hr⟩ := (miss_barrier S).every_residue h m r 0 hm
  exact hmiss ⟨y, hy, hr, 0, Nat.le_refl _, rfl⟩

/-- Use a narrower residue class to exclude any finite initial segment. -/
theorem uniform_progression (m r bound : Nat) (hm : 0 < m) :
    ∃ B, ∀ x : Nat, x % 3 ≠ 0 →
      ∃ k, bound < k ∧ ∃ j, j ≤ B ∧ steps j (r + m*k) = x := by
  let t := r + m*(bound+1)
  have hlt : t < m*(t+1) := by
    have := Nat.mul_le_mul_right (t+1) hm
    omega
  obtain ⟨B, hB⟩ := uniform_residue (m*(t+1)) t (Nat.mul_pos hm (by omega))
  refine ⟨B, ?_⟩
  intro x hx
  obtain ⟨y, _, he, j, hj, hy⟩ := hB x hx
  rw [Nat.mod_eq_of_lt hlt] at he
  let i := y / (m*(t+1))
  refine ⟨bound+1 + (t+1)*i, by omega, j, hj, ?_⟩
  rw [Nat.mul_add, ← Nat.add_assoc, ← Nat.mul_assoc m (t+1)]
  change steps j (t + m*(t+1)*i) = x
  have hy' : t + m*(t+1)*i = y := by
    simpa only [he] using Nat.mod_add_div y (m*(t+1))
  rwa [hy']

private theorem seed {x : Nat} (hx : 0 < x) : ∃ a, Linked x a ∧ a % 3 ≠ 0 := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    rcases Nat.mod_two_eq_zero_or_one x with he | ho
    · obtain ⟨a, ha, ha3⟩ := ih (x/2) (by omega) (by omega)
      have hl := linked_step hx
      rw [step, ite_eq_left he] at hl
      exact ⟨a, hl.trans ha, ha3⟩
    · exact ⟨_, linked_odd ho, by omega⟩

/-- No residue class of any positive modulus misses a component. -/
theorem component_mod {x : Nat} (hx : 0 < x) (m r : Nat) (hm : 0 < m) :
    ∃ y, Linked x y ∧ y % m = r % m := by
  obtain ⟨a, ha, h3⟩ := seed hx
  obtain ⟨_, hB⟩ := uniform_residue m r hm
  obtain ⟨y, hy, he, j, _, hj⟩ := hB a h3
  exact ⟨y, ha.trans (hj ▸ (steps_reach j y).linked hy).symm, he⟩

/-- Every component meets every positive-step progression arbitrarily far out. -/
theorem component_progression {x : Nat} (hx : 0 < x) (m r bound : Nat) (hm : 0 < m) :
    ∃ k, bound < k ∧ Linked x (r + m*k) := by
  obtain ⟨a, ha, h3⟩ := seed hx
  obtain ⟨_, hB⟩ := uniform_progression m r bound hm
  obtain ⟨k, hk, j, _, hj⟩ := hB a h3
  have hy := (steps_reach j (r+m*k)).linked
    (Nat.add_pos_right r (Nat.mul_pos hm (by omega)))
  rw [hj] at hy
  exact ⟨k, hk, ha.trans hy.symm⟩

/-- Agreement with a constant on just one progression tail forces a
step-invariant predicate to be constant on every positive integer. -/
theorem invariant_of_progression {S : Nat → Prop} (hs : Invariant S)
    {m r bound : Nat} (hm : 0 < m) (tail : ∀ k, bound < k → S (r + m*k)) :
    ∀ x, 0 < x → S x := by
  intro x hx
  obtain ⟨k, hk, h⟩ := component_progression hx m r bound hm
  exact (h.iff_of_invariant hs).mpr (tail k hk)

/-- It suffices to settle all sufficiently late terms of one progression. -/
theorem conjecture_iff_progression (m r bound : Nat) (hm : 0 < m) :
    Conjecture ↔ ∀ k, bound < k → Reaches (r + m*k) 1 :=
  ⟨fun h k hk => h _ (Nat.add_pos_right r (Nat.mul_pos hm (by omega))),
   invariant_of_progression reaches_one_invariant hm⟩

end Collatz
