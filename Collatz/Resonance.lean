import Std

/-!
Integer steps of the argument in notes/Phases.md.
The numerators use centered representatives, so they can be negative.
-/
namespace Collatz

/-- q is the NEW modulus. The old modulus is at most 3q. If both
    phases are small, the modular transition is an integer equality. -/
theorem small_phase_step {x y q m : Int}
    (hq : 0 < q) (hm : 1 ≤ m ∧ m ≤ 3)
    (hx : -3*q ≤ 8*x ∧ 8*x ≤ 3*q) (hy : -q ≤ 8*y ∧ 8*y ≤ q)
    (link : m*y % q = x % q) : m*y = x := by
  have d := Int.dvd_iff_emod_eq_zero.mpr
    (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp link)
  have b : (m*y-x).natAbs < q.natAbs := by
    rcases (show m = 1 ∨ m = 2 ∨ m = 3 by omega) with h|h|h <;> rw [h] <;> omega
  have z := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs d b
  omega

def spentPowers (v : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => spentPowers v i + v i

theorem small_phase_run {r q : Nat → Int} {a : Int} {v : Nat → Nat} {t : Nat}
    (step : ∀ i < t, 0 < q i ∧ (1 ≤ a^(v i) ∧ a^(v i) ≤ 3) ∧
      (-3*q i ≤ 8*r i ∧ 8*r i ≤ 3*q i) ∧
      (-q i ≤ 8*r (i+1) ∧ 8*r (i+1) ≤ q i) ∧
      a^(v i)*r (i+1) % q i = r i % q i) :
    a^(spentPowers v t) * r t = r 0 := by
  induction t with
  | zero => simp [spentPowers]
  | succ t ih =>
    obtain ⟨h,l,x,y,e⟩ := step t (by omega)
    rw [spentPowers, Int.pow_add, Int.mul_assoc, small_phase_step h l x y e]
    exact ih (fun i hi => step i (by omega))

/-- With K = a^(1 + extra) and M the remaining B-power, the
    continuous and modular parts add to the actual phase modulo one.
    The conclusion is cleared of the denominator K * M. -/
theorem seed_decomposition {K M : Nat} {r u z : Int} (cp : K.Coprime M)
    (residue : (M : Int) ∣ K*r-u)
    (seed : (K : Int) ∣ M*z+u) :
    ((K*M : Nat) : Int) ∣ K*r-u-M*z := by
  apply Int.ofNat_dvd_left.mpr
  apply cp.mul_dvd_of_dvd_of_dvd
  · apply Int.ofNat_dvd_left.mp
    rw [show (K : Int)*r-u-M*z = (K : Int)*r-(M*z+u) by omega]
    exact Int.dvd_sub (Int.dvd_mul_right _ _) seed
  · apply Int.ofNat_dvd_left.mp
    exact Int.dvd_sub residue (Int.dvd_mul_right _ _)

/-- If doubling a centered residue wraps, both neighboring changes
    cannot be tiny at a frequency far from an integer. All distances
    have been scaled to integer units. -/
theorem wrapped_changes {h q r a b c : Int}
    (far : ∀ k : Int, 16*(h*r-k*q) < -q ∨ q < 16*(h*r-k*q))
    (wrap : 2*a-b = r ∨ 2*a-b = -r)
    (first : -q ≤ 48*(h*a-c*q) ∧ 48*(h*a-c*q) ≤ q) :
    ∀ j : Int, 48*(h*b-j*q) < -q ∨ q < 48*(h*b-j*q) := by
  intro j
  rcases wrap with w|w
  · have u := far (2*c-j)
    rw [← w, Int.mul_sub h, Int.mul_left_comm h 2 a,
        Int.sub_mul (2*c) j q, Int.mul_assoc 2 c q] at u
    omega
  · have u := far (j-2*c)
    rw [show r = b-2*a by omega, Int.mul_sub h, Int.mul_left_comm h 2 a,
        Int.sub_mul j (2*c) q, Int.mul_assoc 2 c q] at u
    omega

end Collatz
