import Collatz.CutReduction
import Collatz.CarryRoots

/-!
# Realizing a shared label

A small gap and a large gap in the inverse tree give occurrences on
opposite sides of a ternary cut. Their odd counts are identical and
their costs can be padded by even steps.
-/

namespace Collatz.Cut

open Function

theorem coast (n e : ℕ) :
    shortcut^[e] (2^e*n) = n ∧ oddInputs e (2^e*n) = 0 := by
  induction e with
  | zero => simp [oddInputs]
  | succ e ih =>
    rw [iterate_succ_apply, oddInputs, pow_succ', mul_assoc, shortcut_even,
      Nat.mul_mod_right, add_zero]
    exact ih

theorem gap_step {e x y : ℕ} (he : 0 < e) (h : 2^e*y = 3*x+1) :
    shortcut^[e] x = y ∧ oddInputs e x = 1 := by
  cases e with
  | zero => omega
  | succ e =>
    rw [pow_succ', mul_assoc] at h
    have ho : x%2 = 1 := by omega
    have hs : shortcut x = 2^e*y := by simp [shortcut,ho]; omega
    rw [iterate_succ_apply, oddInputs, hs, (coast y e).1, (coast y e).2, ho]
    simp

theorem bounded_word {q i v : ℕ} (hv : v%3 ≠ 0) (hi : 4*q ≤ i) :
    ∃ x, shortcut^[i] x = v ∧ oddInputs i x = q := by
  induction q generalizing i v with
  | zero => exact ⟨_,coast v i⟩
  | succ q ih =>
    obtain ⟨e,w,he,he',h,hw⟩ := Carry.cheap_step hv
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (show e ≤ i by omega)
    obtain ⟨x,hx,hq⟩ := ih hw (show 4*q ≤ l by omega)
    have hg := gap_step he h
    refine ⟨x, ?_, ?_⟩
    · rw [iterate_add_apply, hx, hg.1]
    · rw [Nat.add_comm, oddInputs_add_steps, hx, hq, hg.2]

private theorem gap_choice {y : ℕ} (hy : y%9 = 2) (r : ℕ) :
    ∃ v, 2^(6*r+1)*y = 3*v+1 ∧ v%3 ≠ 0 := by
  have he : 2^(6*r+1)*y % 9 = 4 := by
    rw [pow_succ, pow_mul, Nat.mul_mod, Nat.mul_mod _ 2, Nat.pow_mod, hy]
    norm_num
  refine ⟨(2^(6*r+1)*y-1)/3, ?_, ?_⟩ <;> omega

/-- A bound on the cost and the homogeneous error of an inverse word. -/
def HasOffset (q t L : ℕ) : Prop :=
  ∀ {i v : ℕ}, v%3 ≠ 0 → t ≤ i →
    ∃ y : ℕ, shortcut^[i] y = v ∧ oddInputs i y = q ∧ 2^i*v ≤ 3^q*y + 2^i*L

private theorem plain_offset (q : ℕ) : HasOffset q (4*q) (3^q) := by
  intro i v hv hi
  obtain ⟨x,hx,ho⟩ := bounded_word hv hi
  refine ⟨x,hx,ho,?_⟩
  have h := Trace.endpoint_scaled i x
  rwa [hx,ho,mul_add,mul_comm (3^q) (2^i)] at h

def reserve (L d : ℕ) := 6*(3^d+3*3^d*L)+1

private theorem launch {y j m d q t L : ℕ} (ho : HasOffset q t L)
    (hy : y%9 = 2) (he : 3^d*y = 2^j+m)
    {i : ℕ} (r : ℕ) (hi : t+(6*r+1) ≤ i) :
    ∃ x, shortcut^[i] x = y ∧ oddInputs i x = q+1 ∧
      3^(q+1+d)*x + 2^(i-(6*r+1))*3^d ≤ 2^(i+j) + 2^(i-(6*r+1))*2^(6*r+1)*m ∧
      2^(i+j) + 2^(i-(6*r+1))*2^(6*r+1)*m ≤
        3^(q+1+d)*x + 2^(i-(6*r+1))*(3^d + 3*3^d*L) := by
  obtain ⟨v,hv,hv'⟩ := gap_choice hy r
  let e := 6*r+1
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le' (show e ≤ i by omega)
  obtain ⟨x,hx,hq,hupper⟩ := ho (i:=l) hv' (by omega)
  have hg := gap_step (by omega : 0 < 6*r+1) hv
  refine ⟨x, ?_, ?_, ?_⟩
  · rw [hl, add_comm l, iterate_add_apply, hx]
    exact hg.1
  · rw [hl, oddInputs_add_steps, hx, hq, hg.2]
  · have hlower := Digit.homogeneous_le l x
    rw [hx, hq] at hlower
    have heq :
        2^(i+j) + 2^(i-(6*r+1))*2^(6*r+1)*m =
          3*3^d*(2^l*v) + 2^l*3^d := by
      change 2^(i+j) + 2^(i-e)*2^e*m = _
      rw [hl, Nat.add_sub_cancel, pow_add, pow_add]
      calc
        _ = 2^l*2^e*(2^j+m) := by ring
        _ = _ := by
          rw [← he, show 2^l*2^e*(3^d*y) = 2^l*3^d*(2^e*y) by ring, hv]
          ring
    rw [heq, show i-(6*r+1)=l by omega]
    constructor
    · apply Nat.add_le_add_right
      rw [show 3^(q+1+d)*x = 3*3^d*(3^q*x) by rw [pow_add,pow_succ]; ring]
      exact Nat.mul_le_mul_left _ hlower
    · apply le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left (3*3^d) hupper) _)
      rw [pow_add, pow_succ]
      exact le_of_eq (by ring)

def launchTime (q d : ℕ) : ℕ := 4*q + (6*(3^d + 3^(q+1+d))+1)

/-- Any suitable binary exponent and intermediate endpoint give a
shared label at every sufficiently large step number. -/
theorem shared_offset {y j m d q i t L : ℕ} (ho : HasOffset q t L)
    (hy : y%9 = 2) (he : 3^d*y = 2^j+m)
    (hm : 0 < m) (hu : 2*m < 3^d) (hi : t + reserve L d ≤ i) :
    (shortcut^[j] y, q+1+oddInputs j y) ∈ shared (i+j) (ternary (q+1+d) (i+j)) := by
  let r := 3^d + 3*3^d*L
  change t+(6*r+1) ≤ i at hi
  obtain ⟨x,hx,hq,hl,_⟩ := launch ho hy he (i:=i) 0 (by omega)
  obtain ⟨z,hz,ht,_,hr⟩ := launch ho hy he (i:=i) r hi
  have label_eq (w : ℕ) (hw : shortcut^[i] w = y) (hc : oddInputs i w = q+1) :
      label (i+j) w = (shortcut^[j] y, q+1+oddInputs j y) := by
    rw [label, oddInputs_add_steps, add_comm i j, iterate_add_apply, hw, hc]
  refine mem_shared.mpr ⟨⟨x, lt_ternary_iff.mpr ?_, label_eq x hx hq⟩,
    z, ternary_le_iff.mpr ?_, ?_, label_eq z hz ht⟩
  · have hs : 2^(i-(6*0+1))*2^(6*0+1)*m < 2^(i-(6*0+1))*3^d := by
      rw [mul_assoc]
      exact Nat.mul_lt_mul_of_pos_left hu (by positivity)
    omega
  · have hp : r < 2^(6*r+1) := Nat.lt_two_pow_self.trans_le
      (Nat.pow_le_pow_right (by decide) (show r ≤ 6*r+1 by omega))
    have hs : 2^(i-(6*r+1))*(3^d+3*3^d*L) ≤ 2^(i-(6*r+1))*2^(6*r+1)*m := by
      rw [mul_assoc _ _ m]
      exact Nat.mul_le_mul_left _ (hp.le.trans (Nat.le_mul_of_pos_right _ hm))
    omega
  · have hsmall : y < 3*2^j := by
      have ho := Nat.le_mul_of_pos_left (2^j) (show 0 < 3^d by positivity)
      have hp := Nat.le_mul_of_pos_right (3^d) (Nat.two_pow_pos j)
      apply Nat.lt_of_mul_lt_mul_left (a := 3^d)
      rw [mul_left_comm]
      omega
    have hsmall' : y < 3^(q+1)*2^j :=
      hsmall.trans_le (Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) _))
    have hs := Digit.homogeneous_le i z
    rw [hz,ht] at hs
    apply Nat.lt_of_mul_lt_mul_left
    apply lt_of_le_of_lt hs
    rw [pow_add (2:ℕ), mul_left_comm]
    exact Nat.mul_lt_mul_of_pos_left hsmall' (by positivity)

private theorem plain_time (q d : ℕ) : launchTime q d = 4*q + reserve (3^q) d := by
  rw [launchTime,reserve,pow_add,pow_succ]
  ring

/-- Any suitable binary exponent and intermediate endpoint give a
shared label at every sufficiently large step number. -/
theorem shared_launch {y j m d q i : ℕ} (hy : y%9 = 2) (he : 3^d*y = 2^j+m)
    (hm : 0 < m) (hu : 2*m < 3^d) (hi : launchTime q d ≤ i) :
    (shortcut^[j] y, q+1+oddInputs j y) ∈ shared (i+j) (ternary (q+1+d) (i+j)) := by
  rw [plain_time] at hi
  exact shared_offset (plain_offset _) hy he hm hu hi

private theorem odd_suffix {d y z : ℕ} (h : 3^d*(y+1) = 2^d*(z+1)) :
    shortcut^[d] y = z ∧ oddInputs d y = d := by
  induction d generalizing y with
  | zero => simpa [oddInputs] using h
  | succ d ih =>
    have hh : y % 2 = 1 := by
      have hm := congrArg (fun n => n%2) h
      have hp : 3^(d+1)%2 = 1 := by rw [Nat.pow_mod]; simp
      simp only [Nat.mul_mod _ (y+1), hp, one_mul, Nat.mod_mod,
        pow_succ' 2, mul_assoc, Nat.mul_mod_right] at hm
      omega
    have he : 2*(shortcut y+1) = 3*(y+1) := by simp [shortcut,hh]; omega
    have ht : 3^d*(shortcut y+1) = 2^d*(z+1) := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
      rw [mul_left_comm, he, ← mul_assoc, ← pow_succ, h, pow_succ', mul_assoc]
    rw [iterate_succ_apply, (ih ht).1, oddInputs, (ih ht).2, hh]
    simp

/-- A binary congruence produces not just any shared label but one
whose final charge records the orbit of a prescribed start. -/
theorem endpoint_offset {x y d q i m r t L : ℕ} (ho : HasOffset q t L)
    (hy : y%9 = 2)
    (he : 3^d*y = 2^(d+r)+m) (hm : 0 < m) (hu : 2*m < 3^d)
    (hx : m+3^d = 2^d*(x+1)) (hi : t + reserve L d ≤ i) :
    (3^(oddInputs r x)+shortcut^[r] x,q+1+d+oddInputs r x) ∈
      shared (i+(d+r)) (ternary (q+1+d) (i+(d+r))) := by
  have h := shared_offset ho hy he hm hu hi
  have hs : 3^d*(y+1) = 2^d*((x+2^r)+1) := by
    rw [mul_add, he, mul_one, add_assoc, hx, pow_add]
    ring
  have hc : oddInputs (d+r) y = d + oddInputs r x := by
    rw [oddInputs_add_steps, (odd_suffix hs).1, (odd_suffix hs).2, ← mul_one (2^r),
      oddInputs_lift]
  have ht : shortcut^[d+r] y = 3^(oddInputs r x)+shortcut^[r] x := by
    rw [Nat.add_comm d, iterate_add_apply, (odd_suffix hs).1, ← mul_one (2^r),
      shortcut_lift,mul_one,add_comm]
  rwa [ht,hc,← add_assoc (q+1)] at h

theorem charge_offset {x y d q i m r t L : ℕ} (ho : HasOffset q t L)
    (hy : y%9 = 2)
    (he : 3^d*y = 2^(d+r)+m) (hm : 0 < m) (hu : 2*m < 3^d)
    (hx : m+3^d = 2^d*(x+1)) (hi : t + reserve L d ≤ i) :
    ∃ p ∈ shared (i+(d+r)) (ternary (q+1+d) (i+(d+r))),
      p.2 = q+1+d + oddInputs r x := by
  exact ⟨_,endpoint_offset ho hy he hm hu hx hi,rfl⟩

/-- A binary congruence produces not just any shared label but one
whose final charge records the orbit of a prescribed start. -/
theorem shared_charge {x y d q i m r : ℕ} (hy : y%9 = 2)
    (he : 3^d*y = 2^(d+r)+m) (hm : 0 < m) (hu : 2*m < 3^d)
    (hx : m+3^d = 2^d*(x+1)) (hi : launchTime q d ≤ i) :
    ∃ p ∈ shared (i+(d+r)) (ternary (q+1+d) (i+(d+r))),
      p.2 = q+1+d + oddInputs r x := by
  rw [plain_time] at hi
  exact charge_offset (plain_offset _) hy he hm hu hx hi

end Collatz.Cut
