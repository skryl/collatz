import Collatz.LightWindow

/-!
# Lengths and denominators for the weighted criterion

At index b use v = 2^b and a just above sqrt(2 log₂ b).
The normalized cost is a/v times the sum of marked fractions
through binary exponent 162v², plus two summable errors.
-/
namespace Collatz

def tilt (b : Nat) := Nat.sqrt (2*(b.log2+1))+1

def extent (b : Nat) := 162*(2^b*2^b)+1

def ceilingAt (b : Nat) := b+extent b

noncomputable def scaleMass (E : Nat → Prop) (M b : Nat) :=
  tilt b * chargeOn E (M-b) 0 (extent b)

def scaleNoise (M b : Nat) := 2^(M-tilt b*tilt b)+tilt b*2^(M-b)

noncomputable def scaleCost (E : Nat → Prop) (M b : Nat) := scaleNoise M b+scaleMass E M b

theorem tilt_pos (b : Nat) : 0<tilt b := Nat.succ_pos _

theorem tilt_square (b : Nat) :
    2*(b.log2+1) ≤ tilt b*tilt b ∧ tilt b*tilt b ≤ 8*(b.log2+1) := by
  have h := Nat.sqrt_le (2*(b.log2+1))
  have hh := Nat.lt_succ_sqrt (2*(b.log2+1))
  let s := Nat.sqrt (2*(b.log2+1))
  have he : s≤s*s := by
    by_cases hz : s=0
    · simp [hz]
    · exact Nat.le_mul_of_pos_left _ (by omega)
  change s*s≤2*(b.log2+1) at h
  unfold tilt
  refine ⟨Nat.le_of_lt hh,?_⟩
  change (s+1)*(s+1) ≤ _
  rw [Nat.succ_mul,Nat.mul_succ];omega

theorem tilt_limit {b : Nat} (hb : 128≤b) : tilt b*tilt b ≤ b := by
  have h : b≠0 := by omega
  have aux (j : Nat) (hj : 7≤j) : 8*(j+1)≤2^j := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases he : j=6
      · subst j;decide
      have := ih (by omega)
      rw [Nat.pow_succ];omega
  exact Nat.le_trans (tilt_square b).2 (Nat.le_trans (aux _ ((Nat.le_log2 h).mpr hb))
    (Nat.log2_self_le h))

theorem tilt_tail (b : Nat) : b*b ≤ 2^(tilt b*tilt b) := by
  apply Nat.le_trans _ (Nat.pow_le_pow_right (by decide) (tilt_square b).1)
  rw [Nat.mul_comm 2,Nat.pow_mul,Nat.pow_two]
  exact Nat.mul_le_mul (Nat.le_of_lt Nat.lt_log2_self) (Nat.le_of_lt Nat.lt_log2_self)

theorem tilt_room {b : Nat} (hb : 128≤b) : 65536*tilt b≤2^b ∧ tilt b*(b*b)≤2^b := by
  have h : tilt b≤b := Nat.le_trans (Nat.le_mul_of_pos_right _ (tilt_pos b)) (tilt_limit hb)
  have aux (i : Nat) (hi : 32≤i) : 65536*i≤2^i ∧ i*(i*i)≤2^i := by
    induction i with
    | zero => omega
    | succ i ih =>
      by_cases he : i=31
      · subst i;decide
      obtain ⟨h₁,h₂⟩ := ih (by omega)
      rw [Nat.pow_succ]
      refine ⟨by omega,?_⟩
      have h₃ := Nat.mul_le_mul_right i (by omega : 32≤i)
      have h₄ := Nat.mul_le_mul_left (i*i) (by omega : 32≤i)
      rw [Nat.mul_comm (i*i),Nat.mul_comm (i*i)] at h₄
      rw [show (i+1)*((i+1)*(i+1))=i*(i*i)+3*(i*i)+3*i+1 by grind]
      omega
  have he := aux b (by omega)
  exact ⟨Nat.le_trans (Nat.mul_le_mul_left _ h) he.1,
    Nat.le_trans (Nat.mul_le_mul_right _ h) he.2⟩

theorem ceiling_mono {a b : Nat} (h : a≤b) : ceilingAt a≤ceilingAt b := by
  have e := Nat.pow_le_pow_right (by decide : 0<2) h
  have := Nat.mul_le_mul e e
  unfold ceilingAt extent
  omega

theorem ceiling_bounds {b M : Nat} (h : ceilingAt b≤M) :
    b≤M ∧ 162*(2^b*2^b)+1≤M-b := by
  unfold ceilingAt extent at h
  omega

theorem noise_bound {M b : Nat} (hb : 128≤b) (hm : ceilingAt b≤M) :
    b*(b+1)*scaleNoise M b ≤ 4*2^M := by
  have hl := (ceiling_bounds hm).1
  have he := Nat.le_trans (tilt_limit hb) hl
  have h₁ := Nat.mul_le_mul_right (2^(M-tilt b*tilt b)) (tilt_tail b)
  have h₂ := Nat.mul_le_mul_right (2^(M-b)) (tilt_room hb).2
  rw [← Nat.pow_add,Nat.add_sub_of_le he] at h₁
  rw [← Nat.pow_add,Nat.add_sub_of_le hl,Nat.mul_comm (tilt b),Nat.mul_assoc] at h₂
  have h₃ : b*(b+1)≤2*(b*b) := by
    have := Nat.le_mul_of_pos_left b (by omega : 0<b)
    rw [Nat.mul_succ];omega
  apply Nat.le_trans (Nat.mul_le_mul_right _ h₃)
  unfold scaleNoise
  rw [Nat.mul_assoc,Nat.mul_add]
  omega

end Collatz
