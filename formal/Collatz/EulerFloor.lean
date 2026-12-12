import Collatz.FactorTest

/-!
# Summing a staircase over a rectangle

Splitting a rectangle at the rational line between opposite corners
gives two complementary geometric sums. These identities also give a
division algorithm for packing proportional floors at once.
-/

namespace Collatz.Barrier.Strong.Factor.Euler

open Finset Nat

def geom (p n : ℕ) := ∑ i ∈ range n, p^i

theorem geom_eq {p : ℕ} (hp : 0 < p) (n : ℕ) :
    (p-1) * geom p n + 1 = p^n := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    unfold geom at *
    rw [sum_range_succ, Nat.mul_add, pow_succ p n, Nat.mul_comm (p-1) (p^n),
      Nat.mul_sub, Nat.mul_one]
    have hx := Nat.mul_le_mul_left (p^n) (show 1 ≤ p by omega)
    omega

private theorem initial (p h r : ℕ) (hr : r ≤ h) :
    (∑ i ∈ range h, if i < r then p^i else 0) = geom p r := by
  rw [← Finset.sum_filter]
  have he : (range h).filter (fun i => i < r) = range r := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  rw [he]
  rfl

private theorem tail (p h r : ℕ) (hp : 0 < p) (hr : r ≤ h) :
    (p-1)*(∑ i ∈ range h, if r ≤ i then p^i else 0) + p^r = p^h := by
  have hs : (∑ i ∈ range h, if r ≤ i then p^i else 0) + geom p r = geom p h := by
    rw [← initial p h r hr, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rcases lt_or_ge i r with hi|hi
    · simp [hi, not_le.mpr hi]
    · simp [hi, not_lt.mpr hi]
  rw [← geom_eq hp r, ← Nat.add_assoc, ← Nat.mul_add, hs, geom_eq hp h]

private theorem telescope {u v p : ℕ} (hp : 0 < p) (q : ℕ)
    (a b : ℕ → ℕ) (ha : ∀ i < u, a i ≤ v) (hb : ∀ j < v, b j ≤ u)
    (he : ∀ i j, j < a i ↔ b j ≤ i) :
    (p-1)*(∑ i ∈ range u, p^i * geom q (a i)) +
       (∑ j ∈ range v, q^j * p^(b j)) = p^u * geom q v := by
  have hs :
      (∑ i ∈ range u, p^i * geom q (a i)) =
        ∑ j ∈ range v, q^j * ∑ i ∈ range u, if b j ≤ i then p^i else 0 := by
    calc
      _ = ∑ i ∈ range u, ∑ j ∈ range v, if b j ≤ i then q^j*p^i else 0 := by
        refine sum_congr rfl fun i hi => ?_
        rw [← initial q v _ (ha i (mem_range.mp hi)), Finset.mul_sum]
        refine sum_congr rfl fun j _ => ?_
        simp [he i j, Nat.mul_comm]
      _ = _ := by
        rw [sum_comm]
        simp only [Finset.mul_sum, mul_ite, mul_zero]
  rw [hs, Finset.mul_sum, ← sum_add_distrib, geom, Finset.mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [Nat.mul_left_comm, ← Nat.mul_add, tail p u _ hp (hb j (mem_range.mp hj)), Nat.mul_comm]

def low (u v i : ℕ) := i*v/u

def high (u v i : ℕ) := ((i+1)*v-1)/u

theorem low_le {u v i : ℕ} (hi : i < u) : low u v i ≤ v := by
  exact (Nat.div_le_div_right (Nat.mul_le_mul_right v hi.le)).trans
    (Nat.mul_div_cancel_left _ (by omega)).le

theorem high_lt {u v i : ℕ} (hv : 0 < v) (hi : i < u) : high u v i < v := by
  unfold high
  rw [Nat.div_lt_iff_lt_mul (by omega), Nat.mul_comm v]
  exact lt_of_lt_of_le (Nat.sub_lt (by positivity) (by decide)) (Nat.mul_le_mul_right _ hi)

private theorem dual {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (i j : ℕ) :
    j < low u v i ↔ high v u j + 1 ≤ i := by
  unfold low high
  change j+1 ≤ _ ↔ _ < i
  rw [Nat.le_div_iff_mul_le hu, Nat.div_lt_iff_lt_mul hv]
  have : 0 < (j+1)*u := by positivity
  omega

def lower (u v p q : ℕ) := ∑ i ∈ range u, p^i * q^(low u v i)
def upper (u v p q : ℕ) := ∑ i ∈ range u, p^i * q^(high u v i)

private theorem rectangle {u v p : ℕ} (hu : 0 < u) (hv : 0 < v) (hp : 0 < p) (q : ℕ) :
    (p-1) * (∑ i ∈ range u, p^i * geom q (low u v i)) +
      p * upper v u q p = p^u * geom q v := by
  have h := telescope (u := u) (v := v) hp q (low u v) (fun j => high v u j + 1)
    (fun _ hi => low_le hi) (fun _ hj => high_lt hu hj) (dual hu hv)
  unfold upper
  conv_lhs => rhs; rw [Finset.mul_sum]
  simpa only [pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h

theorem swap {u v p q : ℕ}
    (hu : 0 < u) (hv : 0 < v) (hp : 0 < p) (hq : 0 < q) :
    (p-1)*lower u v p q + p*(q-1)*upper v u q p + 1 = p^u * q^v := by
  have hx : lower u v p q = (q-1) * (∑ i ∈ range u, p^i * geom q (low u v i)) + geom p u := by
    rw [lower, Finset.mul_sum, geom, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [Nat.mul_left_comm, ← geom_eq hq, Nat.mul_add, Nat.mul_one]
  rw [hx, show (p-1)*((q-1)*(∑ i ∈ range u, p^i * geom q (low u v i)) + geom p u)
        + p*(q-1)*upper v u q p + 1 =
      (q-1)*((p-1)*(∑ i ∈ range u, p^i * geom q (low u v i)) + p * upper v u q p)
      + ((p-1)*geom p u + 1) by ring]
  rw [rectangle hu hv hp, geom_eq hp, ← geom_eq hq v]
  ring

theorem sum_low {u v p : ℕ} (hu : 0 < u) (hv : 0 < v) (hp : 0 < p) :
    (p-1)*(∑ i ∈ range u, low u v i * p^i) + p * upper v u 1 p = v * p^u := by
  have h := rectangle hu hv hp 1
  have e (i : ℕ) : geom 1 i = i := by simp [geom]
  simpa only [e, Nat.mul_comm] using h

theorem sum_high {u v p : ℕ} (hu : 0 < u) (hv : 0 < v) (hp : 0 < p) :
    (p-1)*(∑ i ∈ range u, high u v i * p^i) + lower v u 1 p + p^u = v * p^u + 1 := by
  have h := telescope (u := u) (v := v) hp 1 (high u v) (fun j => low v u (j+1))
    (fun _ hi => (high_lt hv hi).le)
    (by
      intro j hj
      unfold low
      exact (Nat.div_le_div_right (Nat.mul_le_mul_right u hj)).trans
        (Nat.mul_div_cancel_left _ hv).le)
    (by
      intro i j
      unfold high low
      change j+1 ≤ _ ↔ _ ≤ i
      rw [Nat.le_div_iff_mul_le hu, show (j+1)*u/v ≤ i ↔ (j+1)*u/v < i+1 by omega, Nat.div_lt_iff_lt_mul hv]
      have ha : 0 < (j+1)*u := by positivity
      have hb : 0 < (i+1)*v := by positivity
      omega)
  have e (i : ℕ) : geom 1 i = i := by simp [geom]
  simp only [e, one_pow, one_mul] at h
  have hx : lower v u 1 p + p^u =
      (∑ j ∈ range v, p^(low v u (j+1))) + 1 := by
    have hm := sum_range_succ' (fun j => p^(low v u j)) v
    rw [sum_range_succ, show low v u v = u by unfold low; rw [Nat.mul_div_cancel_left _ hv]] at hm
    simpa only [lower, one_pow, one_mul, low, zero_mul, Nat.zero_div, pow_zero] using hm
  rw [Nat.add_assoc, hx, ← Nat.add_assoc]
  simpa only [Nat.mul_comm] using congrArg (·+1) h

end Collatz.Barrier.Strong.Factor.Euler
