import Collatz.EulerFloor

/-!
# Evaluating both rational staircases by the Euclidean algorithm

Remove the integer slope. In the nonintegral case, swapping axes
exchanges the upper and lower conventions and strictly reduces the
number of columns. The evaluator uses the original width as fuel.
-/

namespace Collatz.Barrier.Strong.Factor.Euler

open Nat Finset

private theorem split_low {u v : ℕ} (hu : 0 < u) (i : ℕ) :
    low u v i = i * (v/u) + low u (v%u) i := by
  unfold low
  have ht : i*v = i*(v%u)+u*(i*(v/u)) := by
    rw [← Nat.mul_left_comm i u, ← Nat.mul_add, Nat.mod_add_div]
  rw [ht, Nat.add_mul_div_left _ _ hu, Nat.add_comm]

private theorem split_high {u v : ℕ} (hu : 0 < u) (he : 0 < v%u) (i : ℕ) :
    high u v i = (i+1)*(v/u) + high u (v%u) i := by
  unfold high
  have ht : (i+1)*v = (i+1)*(v%u)+u*((i+1)*(v/u)) := by
    rw [← Nat.mul_left_comm (i+1) u, ← Nat.mul_add, Nat.mod_add_div]
  have hv : 1 ≤ (i+1)*(v%u) := Nat.mul_pos (Nat.succ_pos _) he
  rw [ht, Nat.add_comm, Nat.add_sub_assoc hv, Nat.add_comm, Nat.add_mul_div_left _ _ hu, Nat.add_comm]

private theorem exact_high {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (he : v%u = 0) (i : ℕ) :
    high u v i = i*(v/u) + (v/u-1) := by
  unfold high
  have hc := Nat.mod_add_div v u
  rw [he, zero_add] at hc
  have hd : 0 < v/u := Nat.pos_of_mul_pos_left (hc.symm ▸ hv : 0 < u*(v/u))
  have hx : u ≤ v := Nat.le_of_dvd hv (Nat.dvd_of_mod_eq_zero he)
  have ht : (i+1)*v-1 = u-1 + u*(i*(v/u)+(v/u-1)) := by
    rw [Nat.mul_add u, Nat.mul_sub, Nat.mul_one, Nat.mul_left_comm u i, hc, Nat.add_mul, Nat.one_mul]
    omega
  rw [ht, Nat.add_mul_div_left _ _ hu, Nat.div_eq_of_lt (by omega : u-1 < u), zero_add]

private theorem reduce_lower {u v : ℕ} (hu : 0 < u) (p q : ℕ) :
    lower u v p q = lower u (v%u) (p*q^(v/u)) q := by
  unfold lower
  refine sum_congr rfl fun i _ => ?_
  rw [split_low hu, pow_add, mul_pow, ← pow_mul, Nat.mul_comm (v/u) i, Nat.mul_assoc]

private theorem reduce_upper {u v : ℕ} (hu : 0 < u) (he : 0 < v%u) (p q : ℕ) :
    upper u v p q = q^(v/u) * upper u (v%u) (p*q^(v/u)) q := by
  unfold upper
  rw [Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [split_high hu he, Nat.succ_mul, pow_add, pow_add, mul_pow, ← pow_mul, Nat.mul_comm (v/u) i]
  ring

private theorem flat_lower {u v : ℕ} (hu : 0 < u) (he : v%u = 0) (p q : ℕ) :
    lower u v p q = geom (p*q^(v/u)) u := by
  rw [reduce_lower hu]
  simp only [he, lower, low, mul_zero, Nat.zero_div, pow_zero, mul_one, geom]

private theorem flat_upper {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (he : v%u = 0) (p q : ℕ) :
    upper u v p q = q^(v/u-1) * geom (p*q^(v/u)) u := by
  rw [upper, geom, Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [exact_high hu hv he, pow_add, mul_pow, ← pow_mul, Nat.mul_comm (v/u) i]
  ring

def eval : ℕ → ℕ → ℕ → ℕ → ℕ → Bool → ℕ
  | 0, _, _, _, _, _ => 0
  | n+1, u, v, p, q, highFlag =>
    let d := v/u
    let r := v%u
    let b := p*q^d
    if r = 0 then
      (if highFlag then q^(d-1) else 1) * ((b^u-1)/(b-1))
    else
      let y := eval n r u q b (!highFlag)
      let z := b^u*q^r-1
      if highFlag then
        q^d * ((z-(q-1)*y)/(q*(b-1)))
      else
        (z-b*(q-1)*y)/(b-1)

theorem eval_eq {u v p q n : ℕ} (hu : 0 < u) (hv : 0 < v)
    (hp : 0 < p) (hq : 1 < q) (h : 1 < p ∨ u ≤ v) (hn : u ≤ n) (flag : Bool) :
    eval n u v p q flag = if flag then upper u v p q else lower u v p q := by
  induction n generalizing u v p q flag with
  | zero => omega
  | succ n ih =>
    have hq' : 0 < q := by omega
    have hb : 1 < p * q^(v/u) := by
      cases h with
      | inl h => exact h.trans_le (Nat.le_mul_of_pos_right p (Nat.pow_pos hq'))
      | inr h =>
        exact (one_lt_pow₀ hq (Nat.div_pos h hu).ne').trans_le (Nat.le_mul_of_pos_left _ hp)
    have hb' : 0 < p * q^(v/u) := by omega
    rw [eval]
    by_cases he : v%u = 0
    · have hg : ((p*q^(v/u))^u - 1)/(p*q^(v/u)-1) = geom (p*q^(v/u)) u := by
        rw [← geom_eq hb', Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by omega)]
      cases flag
      · simp only [he, ite_true, Bool.false_eq_true, ite_false, hg, one_mul]
        exact (flat_lower hu he p q).symm
      · simp only [he, ite_true, hg]
        exact (flat_upper hu hv he p q).symm
    · have hr : 0 < v%u := Nat.pos_of_ne_zero he
      have hu' : v%u ≤ n := Nat.le_of_lt_succ ((Nat.mod_lt v hu).trans_le hn)
      cases flag
      · simp only [ite_eq_right he, Bool.not_false, Bool.false_eq_true, ite_false,
          ih hr hu hq' hb (.inl hq) hu', ite_true]
        rw [reduce_lower hu]
        have hsw := swap hu hr hb' hq'
        rw [show (p*q^(v/u))^u*q^(v%u)-1-p*q^(v/u)*(q-1)*upper (v%u) u q (p*q^(v/u)) =
              (p*q^(v/u)-1)*lower u (v%u) (p*q^(v/u)) q by omega,
          Nat.mul_div_cancel_left _ (by omega)]
      · simp only [ite_eq_right he, Bool.not_true, Bool.false_eq_true, ite_false,
          ih hr hu hq' hb (.inl hq) hu', ite_true]
        rw [reduce_upper hu hr]
        have hsw := swap hr hu hq' hb'
        rw [Nat.mul_comm (q^(v%u))] at hsw
        rw [show (p*q^(v/u))^u*q^(v%u)-1-(q-1)*lower (v%u) u q (p*q^(v/u)) =
              q*(p*q^(v/u)-1)*upper u (v%u) (p*q^(v/u)) q by omega,
          Nat.mul_div_cancel_left _ (Nat.mul_pos hq' (by omega))]

def packLow (p u v : ℕ) : ℕ := (v*p^u-p*eval v v u 1 p true)/(p-1)
def packHigh (p u v : ℕ) : ℕ := (v*p^u+1-p^u-eval v v u 1 p false)/(p-1)

theorem packLow_eq {p u v : ℕ} (hp : 1 < p) (hv : 0 < v) (h : v ≤ u) :
    packLow p u v = ∑ i ∈ range u, low u v i * p^i := by
  rw [packLow, eval_eq hv (hv.trans_le h) Nat.one_pos hp (.inr h) le_rfl, ite_eq_left rfl]
  rw [← sum_low (hv.trans_le h) hv (by omega : 0 < p), Nat.add_sub_cancel,
    Nat.mul_div_cancel_left _ (by omega)]

theorem packHigh_eq {p u v : ℕ} (hp : 1 < p) (hv : 0 < v) (h : v ≤ u) :
    packHigh p u v = ∑ i ∈ range u, high u v i * p^i := by
  rw [packHigh, eval_eq hv (hv.trans_le h) Nat.one_pos hp (.inr h) le_rfl, ite_eq_right (by decide)]
  rw [← sum_high (hv.trans_le h) hv (by omega : 0 < p), Nat.add_sub_cancel,
    Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by omega)]

end Collatz.Barrier.Strong.Factor.Euler
