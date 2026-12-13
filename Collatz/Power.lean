import Collatz.Columns

/-!
A small integer certificate for separating powers of two and three.
Mantissas are rounded in opposite directions. The binary exponent is
kept symbolic, so no natural number with quadrillions of bits is built.
-/
namespace Collatz

structure Box where
  lo : Nat
  hi : Nat
  shift : Nat
deriving Repr

def encloses (a : Box) (v : Nat) : Prop :=
  a.lo * 2^a.shift ≤ v ∧ v ≤ a.hi * 2^a.shift

def roundBox (a : Box) : Box :=
  let d := a.lo.log2 - 160
  ⟨a.lo / 2^d, (a.hi + (2^d-1)) / 2^d, a.shift + d⟩

def squareBox (a : Box) (b : Nat) : Box :=
  ⟨a.lo * a.lo * b, a.hi * a.hi * b, a.shift + a.shift⟩

def powBox : Nat → Nat → Box
  | 0, _ => ⟨1,1,0⟩
  | fuel+1, n =>
    roundBox (squareBox (powBox fuel (n/2)) (3^(n%2)))

theorem roundBox_spec {a : Box} {v : Nat} (h : encloses a v) :
    encloses (roundBox a) v := by
  let d := a.lo.log2 - 160
  have l := Nat.div_mul_le_self a.lo (2^d)
  have u := Nat.lt_div_mul_add (a := a.hi+(2^d-1)) (Nat.two_pow_pos d)
  have ht := Nat.two_pow_pos d
  have le : a.hi ≤ (a.hi+(2^d-1))/2^d*2^d := by omega
  simp only [encloses, roundBox]
  rw [Nat.pow_add, Nat.mul_comm (2^a.shift), ← Nat.mul_assoc, ← Nat.mul_assoc]
  exact ⟨Nat.le_trans (Nat.mul_le_mul_right _ l) h.1,
    Nat.le_trans h.2 (Nat.mul_le_mul_right _ le)⟩

theorem squareBox_spec {a : Box} {v : Nat} (h : encloses a v) (b : Nat) :
    encloses (squareBox a b) (v*v*b) := by
  have e (x : Nat) : x*x*b*2^(a.shift+a.shift) =
      x*2^a.shift*(x*2^a.shift)*b := by rw [Nat.pow_add]; ac_rfl
  simp only [encloses, squareBox, e]
  exact ⟨Nat.mul_le_mul_right b (Nat.mul_le_mul h.1 h.1),
    Nat.mul_le_mul_right b (Nat.mul_le_mul h.2 h.2)⟩

theorem powBox_spec {fuel n : Nat} (h : n < 2^fuel) :
    encloses (powBox fuel n) (3^n) := by
  induction fuel generalizing n with
  | zero =>
    simp at h
    simp [powBox, encloses, h]
  | succ fuel ih =>
    have hl : n/2 < 2^fuel := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr
      (by rwa [Nat.pow_succ] at h)
    have e : 3^n = 3^(n/2)*3^(n/2)*3^(n%2) := by
      rw [← Nat.pow_add, ← Nat.pow_add, show n/2+n/2+n%2 = n by omega]
    rw [e, powBox]
    exact roundBox_spec (squareBox_spec (ih hl) _)

def numerator : Nat := 6234549927241963
def denominator : Nat := 9881527843552324
def limit : Nat := 1000000000000000


theorem box_comparison {a : Box} {v q m : Nat}
    (h : encloses a v) (he : a.shift ≤ q)
    (hl : 2^(q-a.shift) ≤ a.lo)
    (hu : m*a.hi ≤ (m+1)*2^(q-a.shift)) :
    2^q ≤ v ∧ m*v ≤ (m+1)*2^q := by
  have e : 2^q = 2^(q-a.shift) * 2^a.shift := by
    rw [← Nat.pow_add, Nat.sub_add_cancel he]
  rw [e, ← Nat.mul_assoc]
  refine ⟨Nat.le_trans (Nat.mul_le_mul_right _ hl) h.1, ?_⟩
  have ll := Nat.mul_le_mul_left m h.2
  rw [← Nat.mul_assoc] at ll
  exact Nat.le_trans ll (Nat.mul_le_mul_right _ hu)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem certified_ratio :
    2^denominator ≤ 3^numerator ∧
    (3*limit)*3^numerator ≤ (3*limit+1)*2^denominator := by
  apply box_comparison (powBox_spec (n := numerator) (fuel := 53) (by decide)) <;>
    decide +kernel

/-- Geometric error accumulation, with no use of real exponentiation. -/
theorem ratio_power {x y m : Nat} (hl : y ≤ x) (hu : m*x ≤ (m+1)*y) (i : Nat) :
    (m-i)*x^i ≤ m*y^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have e : (m-(i+1))*x ≤ (m-i)*y := by
      have := Nat.mul_le_mul_left (i+1) hl
      rw [Nat.add_mul, Nat.one_mul] at hu this
      rw [Nat.sub_mul, Nat.sub_mul]
      omega
    rw [Nat.pow_succ, Nat.pow_succ, ← Nat.mul_assoc, ← Nat.mul_assoc]
    exact Nat.le_trans (by rw [Nat.mul_right_comm, Nat.mul_right_comm _ (x^i) y];
                           exact Nat.mul_le_mul_right (x^i) e)
      (Nat.mul_le_mul_right y ih)

theorem three_halves {x y b i : Nat} (hb : 0 < b) (hi : i ≤ b)
    (hl : y ≤ x) (hu : (3*b)*x ≤ (3*b+1)*y) : 2*x^i ≤ 3*y^i := by
  have a := ratio_power hl hu i
  have c := Nat.mul_le_mul_right (x^i) (show 2*b ≤ 3*b-i by omega)
  have d := Nat.le_trans c a
  rw [Nat.mul_right_comm, Nat.mul_right_comm 3 b] at d
  exact Nat.le_of_mul_le_mul_right d hb

/-- A single upper approximation separates all ratios up to the stated bound. -/
theorem separation {t s p q b : Nat} (hb : 0 < b) (hq : 0 < q)
    (hl : 2^q ≤ 3^p) (hu : (3*b)*3^p ≤ (3*b+1)*2^q)
    (ht : t ≤ b) (hs : 3^s < 2^t) : 3^s < (3*q)*(2^t-3^s) := by
  have u := three_halves hb ht hl hu
  have g : 3^(s*q) < 3^(p*t) := by
    rw [Nat.pow_mul, Nat.pow_mul]
    apply Nat.lt_of_lt_of_le (Nat.pow_lt_pow_left hs (Nat.ne_of_gt hq))
    rw [← Nat.pow_mul, Nat.mul_comm t q, Nat.pow_mul]
    exact Nat.pow_le_pow_left hl _
  have d := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp g
  have c := Nat.pow_le_pow_right (by decide : 0 < 3) d
  apply Nat.lt_of_not_ge
  intro he
  have h : (3*q)*2^t ≤ (3*q+1)*3^s := by
    rw [Nat.mul_sub] at he
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have v := three_halves hq (Nat.le_refl q) (Nat.le_of_lt hs) h
  rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm t q] at v
  rw [← Nat.pow_mul, ← Nat.pow_mul] at u
  change 3^(s*q+1) ≤ 3^(p*t) at c
  rw [Nat.pow_succ] at c
  have := Nat.pow_pos (a := 3) (n := s*q) (by decide)
  omega

theorem separation_limit {s t : Nat} (ht : t ≤ limit) (hs : 3^s < 2^t) :
    3^s < (3*denominator)*(2^t-3^s) :=
  separation (by decide : 0 < limit) (by decide : 0 < denominator)
    certified_ratio.1 certified_ratio.2 ht hs

end Collatz
