import Collatz.Fiber

/-! Lifting by powers of two. We use only the identity for the cube
of 1 + 3s and congruences of natural numbers. -/

namespace Collatz

/-- Cubing the multiplier increases the precision by exactly one trit. -/
private theorem lift_power {d q : Nat} (he : 2^d = 1 + q) (h3 : q % 3 = 0)
    (k : Nat) : ∃ e u : Nat, 2^e = 1 + q * 3^k * u ∧ u % 3 = 1 := by
  induction k with
  | zero => exact ⟨d, 1, by simpa using he, rfl⟩
  | succ k ih =>
    obtain ⟨e, u, hp, hu⟩ := ih
    obtain ⟨s, hs⟩ := Nat.dvd_mul_right_of_dvd (Nat.dvd_of_mod_eq_zero h3) (3^k)
    refine ⟨e * 3, u + 3 * (s*u*u + s*s*u*u*u), ?_, by omega⟩
    rw [Nat.pow_mul, hp, Nat.pow_succ 3 k, ← Nat.mul_assoc q, hs]
    grind

/-- Zero, one or two applications of the multiplier supply every
possible next trit. The two successive increments agree modulo 3m. -/
private theorem lift_digit {P : Nat → Nat → Prop} {B y e m u : Nat}
    (hP : Barrier P) (hy : 0 < y) (hyP : P (B + e + e) y) (hy3 : y % 3 ≠ 0)
    (he : 2^e = 1 + m * u) (hu : u % 3 = 1) (hm : m % 3 = 0)
    (i j : Nat) : ∃ t, P B (y + t * m) ∧ (j + t) % 3 = i % 3 := by
  let a := u * y
  let b := u * (2^e * y)
  have ha : a % 3 ≠ 0 := by
    simpa [a, Nat.mul_mod u y, hu] using hy3
  have hb : b % 3 = a % 3 := by
    unfold a b
    rw [Nat.mul_mod u (2^e * y), Nat.mul_mod (2^e) y, he,
      Nat.add_mod 1 (m * u), Nat.mul_mod m u, hm, Nat.mul_mod u y]
    simp
  have cases : j % 3 = i % 3 ∨ (j + a) % 3 = i % 3 ∨ (j + (a + b)) % 3 = i % 3 := by
    rw [Nat.add_mod j a, Nat.add_mod j (a+b), Nat.add_mod a b, hb]
    rcases show a % 3 = 1 ∨ a % 3 = 2 by omega with h | h <;> rw [h] <;> omega
  have h₁ : P (B + e) (2^e * y) := hP.scale e hy hyP
  rcases cases with h | h | h
  · exact ⟨0, by simpa using hP.weaken (a := B) (by omega) hyP, h⟩
  · refine ⟨a, ?_, h⟩
    rw [show y + a * m = 2^e * y by unfold a; grind]
    exact hP.weaken (by omega) h₁
  · refine ⟨a + b, ?_, h⟩
    rw [show y + (a + b) * m = 2^e * (2^e * y) by unfold a b; grind]
    exact hP.scale e (Nat.mul_pos (Nat.pow_pos (by decide)) hy) h₁

/-- If 2^d = 1 + q with 3 dividing q, every ternary refinement of
a seed class coprime to 3 retains unbounded budgets. Reserve 2e extra
steps for each new digit, enough for the two possible scalings. -/
theorem lift_seed {P : Nat → Nat → Prop} {a d q : Nat} (hP : Barrier P)
    (ha : ∀ B, ∃ y, 0 < y ∧ P B y ∧ y % q = a % q) (ha3 : a % 3 ≠ 0)
    (he : 2^d = 1 + q) (h3 : q % 3 = 0) : Fiber P q a := by
  intro k r B hr
  induction k generalizing B with
  | zero =>
    obtain ⟨y, hy, hyP, hyr⟩ := ha B
    exact ⟨y, hy, hyP, by simpa using hyr.trans hr.symm⟩
  | succ k ih =>
    obtain ⟨e, u, hp, hu⟩ := lift_power he h3 k
    obtain ⟨y, hy, hyP, hyr⟩ := ih (B + e + e)
    have hm := Nat.dvd_mul_right_of_dvd (Nat.dvd_of_mod_eq_zero h3) (3^k)
    have hy3 : y % 3 ≠ 0 := by
      rw [← Nat.mod_mod_of_dvd y hm, hyr, Nat.mod_mod_of_dvd r hm,
        ← Nat.mod_mod_of_dvd r (Nat.dvd_of_mod_eq_zero h3), hr,
        Nat.mod_mod_of_dvd a (Nat.dvd_of_mod_eq_zero h3)]
      exact ha3
    obtain ⟨i, j, hij⟩ := Nat.mod_eq_mod_iff.mp hyr
    obtain ⟨t, ht, ht3⟩ := lift_digit hP hy hyP hy3 hp hu (Nat.mod_eq_zero_of_dvd hm) i j
    obtain ⟨v, w, hvw⟩ := Nat.mod_eq_mod_iff.mp ht3
    refine ⟨_, by omega, ht, Nat.mod_eq_mod_iff.mpr ⟨v, w, ?_⟩⟩
    rw [Nat.pow_succ]
    grind

end Collatz
