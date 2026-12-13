import Collatz.Outliers

/-!
# Exponential tails for the number of odd digits

A two-sided generating function with integer weights replaces the
second moment. Over any interval of 2^t labels it has mass at most
2(a²+b²)^t. Taking a=v+1, b=v gives a cost O(2^(-u)) outside
the band of width u v for t=16v².
-/
namespace Collatz

theorem digitCount_le (t n : Nat) : digitCount t n ≤ t := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih => rw [digitCount]; omega

def digitWeight (a b t n : Nat) :=
  a^(2*digitCount t n) * b^(2*t-2*digitCount t n)

theorem digitWeight_pair (a b t n : Nat) :
    digitWeight a b (t+1) n + digitWeight a b (t+1) (n+2^t) =
      (a^2+b^2)*digitWeight a b t n := by
  have hc := digitCount_le t n
  have hh := next_bit t n
  obtain ⟨_,he,_⟩ := digit_period t n
  unfold digitWeight
  rw [digitCount,digitCount,he]
  have e : 2*(t+1)-2*(digitCount t n+1)=2*t-2*digitCount t n := by omega
  have f : 2*(t+1)-2*digitCount t n=2+(2*t-2*digitCount t n) := by omega
  rcases Nat.mod_two_eq_zero_or_one (digitEnd t n) with h|h
  · rw [h,show digitEnd t (n+2^t)%2=1 by omega,Nat.add_zero (digitCount t n),e,f,
      show 2*(digitCount t n+1)=2+2*digitCount t n by omega,Nat.pow_add,Nat.pow_add]
    grind
  · rw [h,show digitEnd t (n+2^t)%2=0 by omega,Nat.add_zero (digitCount t n),e,f,
      show 2*(digitCount t n+1)=2+2*digitCount t n by omega,Nat.pow_add,Nat.pow_add]
    grind

theorem digitWeight_bound (a b t s : Nat) :
    windowSum (digitWeight a b t) s (2^t) ≤ (a^2+b^2)^t := by
  induction t with
  | zero => simp [windowSum,digitWeight,digitCount]
  | succ t ih =>
    have h := windowSum_pairs (f := digitWeight a b t) (g := digitWeight a b (t+1))
      (a := 1) (b := a^2+b^2) (c := 0) (L := 2^t)
      (fun i => by rw [Nat.one_mul,digitWeight_pair,Nat.add_zero]; exact Nat.le_refl _) s
    rw [Nat.one_mul,Nat.zero_mul,Nat.add_zero] at h
    rw [Nat.pow_succ',Nat.pow_succ']
    exact Nat.le_trans h (Nat.mul_le_mul_left _ ih)

theorem ratio_gain {v : Nat} (hv : 0<v) : 2*v^v ≤ (v+1)^v := by
  have aux (k : Nat) : (v+k)*v^k ≤ v*(v+1)^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.pow_succ,Nat.pow_succ]
      have g := Nat.mul_le_mul_right (v+1) ih
      have := Nat.zero_le (k*v^k)
      grind
  apply Nat.le_of_mul_le_mul_left _ hv
  simpa only [Nat.two_mul,Nat.mul_add,← Nat.add_mul] using aux v

theorem ratio_cost {x k : Nat} (hx : 0<x) (h : 2*k≤x) : (x+1)^k ≤ 2*x^k := by
  have aux (i : Nat) : x*(x+1)^i ≤ x*x^i+i*(x+1)^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have he := Nat.mul_le_mul_right x ih
      have hh := Nat.mul_le_mul_left i (Nat.le_mul_of_pos_right ((x+1)^i)
        (by omega : 0<x+1))
      rw [Nat.pow_succ,Nat.pow_succ]
      grind
  apply Nat.le_of_mul_le_mul_left _ hx
  have hg := Nat.mul_le_mul_right ((x+1)^k) h
  have := aux k
  rw [Nat.mul_assoc] at hg
  rw [Nat.mul_left_comm]
  omega

theorem digitWeight_cost {v : Nat} (hv : 0<v) :
    ((v+1)^2+v^2)^(16*(v*v)) ≤ 2^16*(2*((v+1)*v))^(16*(v*v)) := by
  let x := 2*((v+1)*v)
  have he : (v+1)^2+v^2=x+1 := by unfold x; grind
  have hg := ratio_cost (x := x) (k := v*v)
    (Nat.mul_pos (by decide) (Nat.mul_pos (by omega) hv))
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega)))
  rw [he,Nat.mul_comm 16,Nat.pow_mul,Nat.pow_mul _ (v*v),← Nat.mul_pow]
  exact Nat.pow_le_pow_left hg _

private theorem one_weight {v u t d : Nat} (hv : 0<v) (h : t+u*v≤d) (hd : d≤2*t) :
    2^u*((v+1)*v)^t ≤ (v+1)^d*v^(2*t-d) := by
  let e := d-(t+u*v)
  have he : d=t+u*v+e := by unfold e; omega
  have ha : 2^u*v^(u*v) ≤ (v+1)^(u*v) := by
    rw [Nat.mul_comm u v,Nat.pow_mul,Nat.pow_mul,← Nat.mul_pow]
    exact Nat.pow_le_pow_left (ratio_gain hv) _
  have hh : 2^u*v^(d-t) ≤ (v+1)^(d-t) := by
    rw [show d-t=u*v+e by omega,Nat.pow_add,Nat.pow_add,← Nat.mul_assoc]
    exact Nat.mul_le_mul ha (Nat.pow_le_pow_left (by omega) _)
  rw [Nat.mul_pow,show (v+1)^d=(v+1)^t*(v+1)^(d-t) by rw [← Nat.pow_add]; congr 1; omega,
    show v^t=v^(d-t)*v^(2*t-d) by rw [← Nat.pow_add]; congr 1; omega,
    Nat.mul_left_comm,Nat.mul_assoc,← Nat.mul_assoc (2^u)]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hh)

theorem digitWeight_tail {v u t : Nat} (hv : 0<v) (s : Nat) :
    (2^u*((v+1)*v)^t)*tally (fun n => u*v≤imbalance t n) s (2^t) ≤
      2*((v+1)^2+v^2)^t := by
  let A := fun n => t+u*v ≤ 2*digitCount t n
  let B := fun n => 2*digitCount t n+u*v ≤ t
  have h (n : Nat) (g : u*v≤imbalance t n) : A n ∨ B n := by
    unfold imbalance at g; unfold A B; omega
  have ha (n : Nat) (g : A n) : 2^u*((v+1)*v)^t ≤ digitWeight (v+1) v t n :=
    one_weight hv g (Nat.mul_le_mul_left _ (digitCount_le _ _))
  have hb (n : Nat) (g : B n) : 2^u*((v+1)*v)^t ≤ digitWeight v (v+1) t n := by
    unfold B at g
    unfold digitWeight
    rw [Nat.mul_comm (v^(2*digitCount t n))]
    have e := one_weight (u := u) (t := t) (d := 2*t-2*digitCount t n) hv
      (by omega) (by omega)
    rwa [show 2*t-(2*t-2*digitCount t n)=2*digitCount t n by omega] at e
  have hi := Nat.le_trans (windowSum_markov ha s (2^t)) (digitWeight_bound _ _ _ _)
  have hj := Nat.le_trans (windowSum_markov hb s (2^t)) (digitWeight_bound _ _ _ _)
  rw [Nat.add_comm (v^2)] at hj
  apply Nat.le_trans (Nat.mul_le_mul_left _ (tally_either h _ _))
  rw [Nat.mul_add,Nat.two_mul]
  exact Nat.add_le_add hi hj

theorem imbalance_tail {v : Nat} (hv : 0<v) (u s : Nat) :
    2^u*tally (fun n => u*v≤imbalance (16*(v*v)) n) s (2^(16*(v*v))) ≤
      2^17*2^(16*(v*v)) := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (Nat.mul_pos (by omega) hv) :
    0<((v+1)*v)^(16*(v*v)))
  rw [Nat.mul_right_comm]
  apply Nat.le_trans (digitWeight_tail hv s)
  apply Nat.le_trans (Nat.mul_le_mul_left 2 (digitWeight_cost hv))
  rw [Nat.mul_pow 2,Nat.pow_succ' (n := 16) (m := 2)]
  exact Nat.le_of_eq (by ac_rfl)

end Collatz
