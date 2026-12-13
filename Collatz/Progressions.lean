import Collatz.Dyadic
import Collatz.Lifting
import Collatz.Transport

/-!
# Every connected component meets every arithmetic progression

We first get all ternary refinements of a single class. Each inverse
odd step can discard a factor of three from the base modulus. Once
the modulus is coprime to six, two affine permutations fill all classes.
-/

namespace Collatz

variable {P : Nat → Nat → Prop}

/-- Some residue carries arbitrarily large budgets. If the top residue
cannot do this, discard all budgets below its cutoff and recurse. -/
private theorem seed_class (hP : Barrier P) {q : Nat}
    (u : Nat) (h : ∀ B, ∃ y, y % 3 ≠ 0 ∧ P B y ∧ y % q < u) :
    ∃ a, a % 3 ≠ 0 ∧ ∀ B, ∃ y, 0 < y ∧ P B y ∧ y % q = a % q := by
  induction u with
  | zero =>
    obtain ⟨_, _, _, hlt⟩ := h 0
    omega
  | succ u ih =>
    by_cases top : ∀ B, ∃ y, y % 3 ≠ 0 ∧ P B y ∧ y % q = u
    · obtain ⟨a, ha, _, he⟩ := top 0
      refine ⟨a, ha, ?_⟩
      intro B
      obtain ⟨y, hy, hyP, hyq⟩ := top B
      exact ⟨y, by omega, hyP, hyq.trans he.symm⟩
    · obtain ⟨b, hb⟩ := Classical.not_forall.mp top
      apply ih
      intro B
      obtain ⟨y, hy, hyP, hlt⟩ := h (B+b)
      have hne : y % q ≠ u := fun he => hb ⟨y, hy, hP.weaken (by omega) hyP, he⟩
      exact ⟨y, hy, hP.weaken (by omega) hyP, by omega⟩

/-- Choose a predecessor that is again a unit modulo three. If a first
choice gives a multiple of three, two extra doublings repair it. -/
private theorem next_unit {a : Nat} (ha : a % 3 ≠ 0) :
    ∃ d b : Nat, 2^d * a = 3*b+1 ∧ b % 3 ≠ 0 := by
  obtain ⟨d, t, he⟩ : ∃ d t : Nat, 2^d * a = 3*t+1 := by
    by_cases ha' : a % 3 = 1
    · exact ⟨2, 4*a/3, by change 4*a = _; omega⟩
    · exact ⟨1, 2*a/3, by change 2*a = _; omega⟩
  by_cases ht : t % 3 = 0
  · refine ⟨2+d, 4*t+1, ?_, by omega⟩
    rw [Nat.pow_add, Nat.mul_assoc, he]
    omega
  · exact ⟨d, t, he, ht⟩

private theorem fill (hP : Barrier P) {q a : Nat} (hq : q % 2 = 1) (ha : a % 3 ≠ 0)
    (hf : Fiber P q a) : ∀ r, Fiber P q r := by
  induction q using Nat.strongRecOn generalizing a with
  | ind q ih =>
    by_cases h3 : q % 3 = 0
    · obtain ⟨p, rfl⟩ := Nat.dvd_of_mod_eq_zero h3
      have hp : p % 2 = 1 := by omega
      obtain ⟨d, b, he, hb⟩ := next_unit ha
      have h := hf.scale hP hq d
      rw [he] at h
      have hall := ih p (by omega) hp hb (h.strip hP hp)
      intro r k t B _
      rw [Nat.mul_assoc, Nat.mul_left_comm 3, ← Nat.pow_succ']
      exact hall t (k+1) t B rfl
    · exact affine_full hq h3 (Fiber P q) (fun _ _ he h => h.congr he)
        (fun _ h => h.double hP hq) (fun _ h => h.inverse hP hq) ⟨a, hf⟩

private theorem odd_progression (hP : Barrier P) (h : ∀ B, ∃ y, y % 3 ≠ 0 ∧ P B y)
    (m r B : Nat) (hm : m % 2 = 1) :
    ∃ y, 0 < y ∧ P B y ∧ y % m = r % m := by
  obtain ⟨d, hd, he⟩ := two_period (q := 3*m) (by omega)
  rw [Nat.mod_eq_of_lt (show 1 < 3*m by omega)] at he
  let q := 3*m * (2^d / (3*m))
  have heq : 2^d = 1 + q := by
    unfold q
    rw [← he, Nat.mod_add_div]
  have hq : q % 2 = 1 := by
    cases d with
    | zero => omega
    | succ d => rw [Nat.pow_succ'] at heq; omega
  have h3 : 3 ∣ q := Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right 3 m) _
  have hmq : m ∣ q := Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left m 3) _
  obtain ⟨a, ha3, ha⟩ := seed_class hP (q := q) q (fun b => by
    obtain ⟨y, hy, hyP⟩ := h b
    exact ⟨y, hy, hyP, Nat.mod_lt _ (by omega)⟩)
  have hf := lift_seed hP ha ha3 heq (Nat.mod_eq_zero_of_dvd h3)
  obtain ⟨y, hy, hyP, hyr⟩ := fill hP hq ha3 hf r 0 r B rfl
  simp only [Nat.pow_zero, Nat.mul_one] at hyr
  exact ⟨y, hy, hyP, by rw [← Nat.mod_mod_of_dvd y hmq, hyr, Nat.mod_mod_of_dvd r hmq]⟩

/-- If there are arbitrarily deep barriers at vertices coprime to three,
there are arbitrarily deep barriers within every residue class. -/
theorem Barrier.every_residue (hP : Barrier P) (h : ∀ B, ∃ y, y % 3 ≠ 0 ∧ P B y)
    (m r B : Nat) (hm : 0 < m) : ∃ y, 0 < y ∧ P B y ∧ y % m = r % m :=
  all_moduli hP (odd_progression hP h) m r B hm

end Collatz
