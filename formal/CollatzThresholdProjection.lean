import Std

/-! Integer rounding and affine propagation in a Collatz slope-threshold
argument. All rational slopes are represented by numerator and denominator. -/
namespace CollatzThresholdProjection

def ceilQuot (y d : Nat) : Nat := y/d + if y%d = 0 then 0 else 1

def helper (y d : Nat) : Nat := d * ceilQuot y d

theorem helper_bounds (y d : Nat) (hd : 0 < d) :
    y ≤ helper y d ∧ helper y d < y+d := by
  have hr := Nat.div_add_mod y d
  have hlt := Nat.mod_lt y hd
  by_cases h : y%d = 0
  · simp [helper,ceilQuot,h]
    omega
  · simp [helper,ceilQuot,h,Nat.mul_add]
    omega

theorem helper_least (y d z : Nat) (hd : 0 < d) (hz : y ≤ z) (hdiv : d ∣ z) :
    helper y d ≤ z := by
  obtain ⟨k,rfl⟩ := hdiv
  have hb := (helper_bounds y d hd).2
  by_cases le : ceilQuot y d ≤ k
  · exact Nat.mul_le_mul_left d le
  · have h := Nat.mul_le_mul_left d (show k+1 ≤ ceilQuot y d by omega)
    rw [Nat.mul_succ] at h
    change _ ≤ helper y d at h
    omega

/-- After ell halvings of the least dyadic multiple above floor(A/B), the
landing is either the new center or exactly one greater. -/
theorem helper_landing (A B ell : Nat) :
    let d := 2^ell
    let z := helper (A/B) d
    A/(B*d) ≤ z/d ∧ z/d ≤ A/(B*d)+1 := by
  dsimp only
  rw [← Nat.div_div_eq_div_mul]
  simp only [helper, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _), ceilQuot]
  split <;> omega

/-- Start in the interval from floor(A/B) to floor(A/B)+W, and take an affine
path of slope C/D and intercept F/D. The hypotheses C≤D, C W≤2D and F≤K D
are the path estimates. The new integer state lies between floor(CA/(BD))
and that center plus K+2. This includes both endpoints of the input interval. -/
theorem propagate {A B C D W K y z F : Nat} (hB : 0<B) (hC : 0<C) (hD : 0<D)
    (hlo : A/B ≤ y) (hhi : y ≤ A/B+W)
    (slope : C ≤ D) (width : C*W ≤ 2*D) (offset : F ≤ K*D)
    (path : D*z = C*y+F) :
    C*A/(B*D) ≤ z ∧ z ≤ C*A/(B*D)+K+2 := by
  have posBD := Nat.mul_pos hB hD
  have rem := Nat.div_add_mod A B
  have remLt := Nat.mod_lt A hB
  have hL : A < B*(y+1) := by
    have hm := Nat.mul_le_mul_left B hlo
    rw [Nat.mul_succ]
    omega
  have hU : B*y ≤ A+B*W := by
    have hm := Nat.mul_le_mul_left B hhi
    rw [Nat.mul_add] at hm
    omega
  have hcoef : B*(C*y) ≤ B*(D*z) := Nat.mul_le_mul_left B (by omega)
  constructor
  · suffices C*A < (z+1)*(B*D) from Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul posBD).mpr this)
    calc
      C*A < C*(B*(y+1)) := Nat.mul_lt_mul_of_pos_left hL hC
      _ = B*(C*y)+B*C := by rw [Nat.mul_succ,Nat.mul_add]; simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
      _ ≤ B*(D*z)+B*D := Nat.add_le_add hcoef (Nat.mul_le_mul_left B slope)
      _ = (z+1)*(B*D) := by rw [Nat.succ_mul]; congr 1; ac_rfl
  · have hbound : (B*D)*z ≤ C*A+(B*D)*(K+2) := by
      calc
        (B*D)*z = B*(C*y)+B*F := by rw [Nat.mul_assoc,path,Nat.mul_add]
        _ = C*(B*y)+B*F := by congr 1; ac_rfl
        _ ≤ C*(A+B*W)+B*(K*D) :=
          Nat.add_le_add (Nat.mul_le_mul_left C hU) (Nat.mul_le_mul_left B offset)
        _ = C*A+B*(C*W)+B*(K*D) := by rw [Nat.mul_add]; simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
        _ ≤ C*A+B*(2*D)+B*(K*D) :=
          Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left B width) _) _
        _ = C*A+(B*D)*(K+2) := by
          rw [Nat.mul_add]; simp only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
    have hd : z ≤ (C*A+(B*D)*(K+2))/(B*D) :=
      (Nat.le_div_iff_mul_le posBD).mpr ((Nat.mul_comm z (B*D)) ▸ hbound)
    rw [Nat.add_mul_div_left _ _ posBD] at hd
    omega

/-- The crossing of a threshold from strictly above must be an even step,
and the new slope is strictly greater than half that threshold. -/
theorem first_crossing {Q C D : Nat} {odd : Bool}
    (before : D < Q*C)
    (after : Q*((if odd then 3 else 1)*C) ≤ 2*D) :
    odd = false ∧ 2*D < 2*(Q*((if odd then 3 else 1)*C)) := by
  cases odd with
  | false => simp; omega
  | true =>
    simp only [if_true] at after
    have he : Q*(3*C) = 3*(Q*C) := by ac_rfl
    rw [he] at after
    omega

/-- At a fixed time and threshold, at most one odd count can give a total
slope in the band (1/(2Q),1/Q]. -/
theorem band_count_unique {Q t s r : Nat}
    (hs : Q*3^s ≤ 2^t ∧ 2^t < 2*(Q*3^s))
    (hr : Q*3^r ≤ 2^t ∧ 2^t < 2*(Q*3^r)) : s = r := by
  have impossible (a b : Nat) (lt : a < b) (hh : Q*3^b ≤ 2^t) (hl : 2^t < 2*(Q*3^a)) : False := by
    have h := Nat.mul_le_mul_left Q (Nat.pow_le_pow_right (by decide : 0<3) (show a+1≤b by omega))
    rw [Nat.pow_succ, ← Nat.mul_assoc] at h
    omega
  rcases Nat.lt_trichotomy s r with lt | eq | lt
  · exact (impossible s r lt hr.1 hs.2).elim
  · exact eq
  · exact (impossible r s lt hs.1 hr.2).elim

end CollatzThresholdProjection
