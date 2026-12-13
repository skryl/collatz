import Collatz.Fiber
import Collatz.Permutation

/-! Transport of full residue classes along the two local Collatz rules. -/

namespace Collatz

variable {P : Nat → Nat → Prop}

private theorem smaller_mod {a b q m : Nat} (h : a % m = b % m) (hd : q ∣ m) :
    a % q = b % q := by
  simpa only [Nat.mod_mod_of_dvd _ hd] using congrArg (· % q) h

private theorem mul_congr {a b m : Nat} (t : Nat) (h : a % m = b % m) :
    t * a % m = t * b % m := by rw [Nat.mul_mod, h, ← Nat.mul_mod]

private theorem scale_period {d m : Nat} (h : 2^d % m = 1 % m) (a : Nat) :
    2^d * a % m = a % m := by
  rw [Nat.mul_mod, h, ← Nat.mul_mod, Nat.one_mul]

private theorem odd_extension {q : Nat} (hq : q % 2 = 1) (k : Nat) :
    q * 3^k % 2 = 1 := by rw [Nat.mul_mod, hq, Nat.pow_mod, show 3 % 2 = 1 by decide, Nat.one_pow]

theorem Fiber.congr {q a b : Nat} (h : Fiber P q a) (he : a % q = b % q) :
    Fiber P q b :=
  fun k r B hr => h k r B (hr.trans he.symm)

/-- To double a class, first divide the requested refinement by two
modulo the full odd modulus, using a positive period of two. -/
theorem Fiber.double {q a : Nat} (h : Fiber P q a) (hP : Barrier P) (hq : q % 2 = 1) :
    Fiber P q (2*a) := by
  intro k r B hr
  obtain ⟨_ | d, hd, he⟩ := two_period (odd_extension hq k)
  · omega
  have he' := smaller_mod he (Nat.dvd_mul_right q (3^k))
  have ht : 2^d * r % q = a % q := by
    rw [mul_congr _ hr, ← Nat.mul_assoc, ← Nat.pow_succ]
    exact scale_period he' a
  obtain ⟨y, hy, hb, hy'⟩ := h k _ (B+1) ht
  refine ⟨2*y, by omega, hP.double hy hb, ?_⟩
  rw [mul_congr _ hy', ← Nat.mul_assoc, ← Nat.pow_succ']
  exact scale_period he r

theorem Fiber.scale {q a : Nat} (h : Fiber P q a) (hP : Barrier P) (hq : q % 2 = 1) (d : Nat) :
    Fiber P q (2^d * a) := by
  induction d with
  | zero => simpa using h
  | succ d ih =>
    rw [Nat.pow_succ', Nat.mul_assoc]
    exact ih.double hP hq

/-- A positive period makes a witness even while preserving its residue. -/
private theorem pullback {m r B : Nat} (hP : Barrier P) (hm : m % 2 = 1)
    (h : ∀ b, ∃ z, 0 < z ∧ P b z ∧ z % (3*m) = (3*r+1) % (3*m)) :
    ∃ y, 0 < y ∧ P B y ∧ y % m = r % m := by
  obtain ⟨_ | d, hd, hp⟩ := two_period (q := 3*m) (by omega)
  · omega
  obtain ⟨z, hz, hb, he⟩ := h (B+1+(d+1))
  have hl := hP.scale (d+1) hz hb
  have hh := (scale_period hp z).trans he
  have h3 := smaller_mod hh (Nat.dvd_mul_right 3 m)
  let y := (2^(d+1) * z) / 3
  have heq : 2^(d+1) * z = 3*y+1 := by unfold y; omega
  have hy : y % 2 = 1 := by
    rw [Nat.pow_succ', Nat.mul_assoc] at heq
    omega
  rw [heq] at hl hh
  refine ⟨y, by omega, hP.odd hy hl, Nat.mod_eq_mod_iff.mpr ?_⟩
  obtain ⟨a, b, hab⟩ := Nat.mod_eq_mod_iff.mp hh
  rw [Nat.mul_left_comm a, Nat.mul_left_comm b] at hab
  exact ⟨a, b, by omega⟩

/-- A single inverse odd step consumes one digit of precision. -/
theorem Fiber.inverse {q a : Nat} (h : Fiber P q (3*a+1)) (hP : Barrier P) (hq : q % 2 = 1) :
    Fiber P q a := by
  intro k r B hr
  have ht : (3*r+1) % q = (3*a+1) % q := by
    rw [Nat.add_mod, mul_congr 3 hr, ← Nat.add_mod]
  apply pullback hP (odd_extension hq k)
  intro b
  simpa only [Nat.pow_succ', Nat.mul_left_comm q 3] using h (k+1) _ b ht

theorem Fiber.strip {q a : Nat} (h : Fiber P (3*q) (3*a+1)) (hP : Barrier P) (hq : q % 2 = 1) :
    Fiber P q a := by
  intro k r B hr
  have ht : (3*r+1) % (3*q) = (3*a+1) % (3*q) := by
    rw [Nat.add_mod, Nat.mul_mod_mul_left, hr, ← Nat.mul_mod_mul_left, ← Nat.add_mod]
  apply pullback hP (odd_extension hq k)
  intro b
  simpa only [Nat.mul_assoc] using h k _ b ht

end Collatz
