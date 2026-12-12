import Collatz.CutLaunch
import Collatz.CarryExact

/-!
# A bounded interval of binary exponents realizes each required cut

The binary unit lemma applies after any prescribed lower bound on
the exponent, since powers of two can be inverted modulo 3^s.
Each small start outside the class two modulo three therefore
supplies a family of shared charges with uniformly bounded gaps.
-/

namespace Collatz.Cut

def stepSize (d : ℕ) : ℕ := 2*3^(d+1)

private theorem power_in_range (d b z : ℕ) (hz : z%3 ≠ 0) :
    ∃ h, h ≤ stepSize d ∧ 2^(b+h) ≡ z [MOD 3^(d+2)] := by
  let B := 3^(d+2)
  let v := (B+1)/2
  have h₂ : B%2 = 1 := by unfold B; rw [Nat.pow_mod]; simp
  have h₃ : B%3 = 0 := by unfold B; rw [pow_succ]; simp
  have he : 2*v = 1+B := by unfold v; omega
  have hv : v%3 ≠ 0 := by omega
  have hu : (z*v^b)%3 ≠ 0 := by
    intro hh
    rcases (show Nat.Prime 3 by decide).dvd_mul.mp (Nat.dvd_of_mod_eq_zero hh) with h | h
    · exact hz (Nat.mod_eq_zero_of_dvd h)
    · exact hv (Nat.mod_eq_zero_of_dvd ((show Nat.Prime 3 by decide).dvd_of_dvd_pow h))
  obtain ⟨h,_,hh,he'⟩ := Carry.binary_unit_offset (d+1) (z*v^b) 0 hu
  have hb : 2 * v ≡ 1 [MOD B] := by rw [he]; simp [Nat.ModEq]
  have hmod : z*v^b ≡ 2^h [MOD B] := by simpa only [mul_zero,add_zero] using he'
  refine ⟨h,hh,?_⟩
  rw [pow_add (2:ℕ)]
  apply ((hmod.symm).mul_left (2^b)).trans
  rw [mul_left_comm, ← mul_pow]
  simpa using (hb.pow b).mul_left z

private theorem near_power {m d : ℕ} (hd : 0 < d) (hm : m%3 ≠ 0) (hu : 2*m < 3^d) (r : ℕ) :
    ∃ h y : ℕ, h ≤ stepSize d ∧ y%9 = 2 ∧ 3^d*y = 2^(d+(r+h))+m := by
  have h₃ : 3^d%3 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self _ hd.ne')
  have hi : (2*3^d-m)%3 ≠ 0 := by omega
  obtain ⟨h,hh,he⟩ := power_in_range d (d+r) (2*3^d-m) hi
  have hs := he.add_right m
  rw [Nat.sub_add_cancel (by omega), add_assoc d, pow_add (3:ℕ)] at hs
  have hv : 3^d ∣ 2^(d+(r+h))+m := by
    rw [← Nat.modEq_zero_iff_dvd]
    exact (hs.of_mul_right _).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _))
  obtain ⟨y,hy⟩ := hv
  rw [hy, mul_comm 2] at hs
  have hz : y ≡ 2 [MOD 9] := Nat.ModEq.mul_left_cancel' (by positivity : 3^d ≠ 0) hs
  exact ⟨h,y,hh,hz,hy.symm⟩

/-- Select the unique scale for which the offset m is positive
and less than half a ternary unit. -/
theorem place {x a : ℕ} (hx : Small a x) (hr : x%3 ≠ 2) :
    ∃ d m, 0 < d ∧ d < a ∧ 0 < m ∧ 2*m < 3^d ∧ m%3 ≠ 0 ∧
      m+3^d = 2^d*(x+1) := by
  have hp := hx.1
  have h : ∃ i : ℕ, 2^i*(x+1) < 3^i := ⟨a,hx.2⟩
  have hs := Nat.find_spec h
  have hu : Nat.find h ≤ a := Nat.find_min' h hx.2
  have hl : ∀ i < Nat.find h, ¬ 2^i*(x+1) < 3^i := fun _ => Nat.find_min h
  generalize Nat.find h = e at hs hu hl
  cases e with
  | zero => simp at hs
  | succ d =>
    have hd : 0 < d := by
      by_contra! hh
      rw [show d=0 by omega] at hs
      norm_num at hs
      omega
    have h₃ : 3^d%2 = 1 := by rw [Nat.pow_mod]; simp
    have h₂ : (2^d*(x+1))%2 = 0 :=
      Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (dvd_pow_self _ hd.ne') _)
    have hm := le_of_not_gt (hl d (Nat.lt_succ_self _))
    obtain ⟨m,he⟩ := Nat.exists_eq_add_of_le' hm
    refine ⟨d,m,hd,hu,by omega,?_,?_,he.symm⟩
    · rw [pow_succ', pow_succ', mul_assoc, he] at hs
      omega
    · have hf : 3^d%3 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self _ hd.ne')
      intro hz
      have he' : (2^d * (x+1)) % 3 = 0 := by omega
      rcases (show Nat.Prime 3 by decide).dvd_mul.mp (Nat.dvd_of_mod_eq_zero he') with h | h
      · have := (show Nat.Prime 3 by decide).dvd_of_dvd_pow h
        omega
      · omega

/-- The step bound depends on the chosen start and scale only. The
required initial length can depend on the actual cut. -/
theorem recover {x a d m : ℕ} (hd : 0 < d) (ha : d < a)
    (hm : 0 < m) (hu : 2*m < 3^d) (hr : m%3 ≠ 0)
    (he : m+3^d = 2^d*(x+1)) :
    ∃ C : ℕ, ∀ k r : ℕ, C+r ≤ k →
      ∃ p ∈ shared k (ternary a k),
        a + oddInputs r x ≤ p.2 ∧ p.2 ≤ a + oddInputs r x + stepSize d := by
  let q := a-d-1
  have hq : a = q+1+d := by unfold q; omega
  refine ⟨launchTime q d + d + stepSize d, ?_⟩
  intro k r hk
  obtain ⟨h,y,hh,hy,hz⟩ := near_power hd hr hu r
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' (show d+(r+h) ≤ k by omega)
  rw [hq]
  obtain ⟨p,hp,hc⟩ := shared_charge hy hz hm hu he (show launchTime q d ≤ i by omega)
  rw [oddInputs_add_steps] at hc
  have := count_bound h (shortcut^[r] x)
  exact ⟨p,hp,by omega,by omega⟩

end Collatz.Cut
