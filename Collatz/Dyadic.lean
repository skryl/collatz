import Collatz.Barrier

/-!
# Lifting from odd moduli

To hit an even residue modulo `2*d`, double a representative modulo `d`.
For an odd residue `r`, a representative of `(3*r+1)/2` modulo `3*d` can
be doubled and then pulled back along the odd rule. Either construction
removes a factor of two from the modulus in the premise. Each pullback
uses one unit of the barrier, so request the representative at level
`B+1` or `B+2`, respectively.
-/

namespace Collatz

private theorem lift_even_modulus {P : Nat → Nat → Prop} (hP : Barrier P) {d : Nat}
    (small : ∀ r B : Nat, r < d → ∃ k, 0 < r + d * k ∧ P B (r + d * k))
    (triple : ∀ r B : Nat, r < 3 * d → ∃ k, 0 < r + 3 * d * k ∧ P B (r + 3 * d * k))
    (r B : Nat) (hr : r < 2 * d) : ∃ k, 0 < r + 2 * d * k ∧ P B (r + 2 * d * k) := by
  rcases Nat.mod_two_eq_zero_or_one r with he | ho
  · obtain ⟨k, hk, h⟩ := small (r / 2) (B + 1) (by omega)
    refine ⟨k, ?_⟩
    rw [Nat.mul_assoc]
    have h' := hP.double hk h
    rw [Nat.mul_add, show 2 * (r / 2) = r by omega] at h'
    exact ⟨by omega, h'⟩
  · obtain ⟨k, hk, h⟩ := triple ((3 * r + 1) / 2) (B + 2) (by omega)
    refine ⟨k, ?_⟩
    have h' := hP.double hk h
    rw [Nat.mul_assoc, Nat.mul_add] at h'
    rw [Nat.mul_assoc]
    have heq : 2 * ((3 * r + 1) / 2) + 2 * (3 * (d * k)) = 3 * (r + 2 * (d * k)) + 1 := by
      omega
    rw [heq] at h'
    exact ⟨by omega, hP.odd (by omega) h'⟩

/-- Keep the odd factor `t` free so that the recursive step can triple it. -/
private theorem lift_odd_multiple {P : Nat → Nat → Prop} (hP : Barrier P)
    (h : ∀ m r B : Nat, m % 2 = 1 → ∃ y, 0 < y ∧ P B y ∧ y % m = r % m)
    (m : Nat) (hm : 0 < m) (t : Nat) (ht : t % 2 = 1)
    (r B : Nat) (hr : r < m * t) : ∃ k, 0 < r + m * t * k ∧ P B (r + m * t * k) := by
  induction m using Nat.strongRecOn generalizing t r B with
  | ind m ih =>
    rcases Nat.mod_two_eq_zero_or_one m with he | ho
    · let d := m / 2
      have hmul : m * t = 2 * (d * t) := by
        rw [← Nat.mul_assoc, show 2 * d = m by unfold d; omega]
      rw [hmul] at hr ⊢
      apply lift_even_modulus hP _ _ r B hr
      · exact ih d (by unfold d; omega) (by unfold d; omega) t ht
      · rw [show 3 * (d * t) = d * (3 * t) by ac_rfl]
        exact ih d (by unfold d; omega) (by unfold d; omega) (3 * t) (by omega)
    · obtain ⟨y, hy, hB, hmod⟩ := h (m * t) r B (by rw [Nat.mul_mod, ho, ht])
      refine ⟨y / (m * t), ?_⟩
      rw [Nat.mod_eq_of_lt hr] at hmod
      rw [← hmod, Nat.mod_add_div]
      exact ⟨hy, hB⟩

/-- Meeting every residue class at every level for odd moduli suffices for every modulus. -/
theorem all_moduli {P : Nat → Nat → Prop} (hP : Barrier P)
    (h : ∀ m r B : Nat, m % 2 = 1 → ∃ y, 0 < y ∧ P B y ∧ y % m = r % m)
    (m r B : Nat) (hm : 0 < m) : ∃ y, 0 < y ∧ P B y ∧ y % m = r % m := by
  have ht := lift_odd_multiple hP h m hm 1 rfl
  rw [Nat.mul_one] at ht
  obtain ⟨k, hy, hB⟩ := ht (r % m) B (Nat.mod_lt r hm)
  exact ⟨_, hy, hB, by rw [Nat.add_mul_mod_self_left, Nat.mod_mod]⟩

end Collatz
