import Collatz.BarrierPadeBounds
import Mathlib.Data.Nat.Dist

/-!
# Separation of integer multiples of large powers of two and three

Use the Padé congruence at one of two neighboring scales. Choosing parity
according to the sign of the discrepancy makes the resulting integer a
strictly positive multiple of the modulus. Its two small coefficients
give the contradiction.
-/

namespace Collatz.Barrier

open Pade

private theorem select_sign (x y k : ℕ) (hk : 0 < k) :
    ∃ l : ℕ, l ≤ k ∧ k ≤ l+1 ∧
      (x : ℤ)-y = (-1 : ℤ)^(5*l) * (Nat.dist x y : ℤ) := by
  have hneg : (-1 : ℤ)^(5*k) = -((-1 : ℤ)^(5*(k-1))) := by
    rw [show 5*k = 5*(k-1)+5 by omega, pow_add]
    norm_num
  have hp := neg_one_pow_eq_or ℤ (5*k)
  unfold Nat.dist
  rcases hp with h|h
  · rw [h] at hneg
    have h' : (-1 : ℤ)^(5*(k-1)) = -1 := by omega
    by_cases hy : y ≤ x
    · exact ⟨k, by omega, by omega, by rw [h, one_mul]; omega⟩
    · exact ⟨k-1, by omega, by omega, by rw [h', neg_one_mul]; omega⟩
  · rw [h] at hneg
    have h' : (-1 : ℤ)^(5*(k-1)) = 1 := by omega
    by_cases hy : y ≤ x
    · exact ⟨k-1, by omega, by omega, by rw [h', one_mul]; omega⟩
    · exact ⟨k, by omega, by omega, by rw [h, neg_one_mul]; omega⟩

private theorem certificate {l U x y : ℕ} (hx : x = 8^(9*l)*U)
    (hy : 9^(9*l) ∣ y)
    (hs : (x : ℤ)-y = (-1 : ℤ)^(5*l) * (Nat.dist x y : ℤ)) :
    9^(9*l) ∣ Nat.dist x y * mainPart (14*l) (5*l) + U * remainder (14*l) (5*l) := by
  have hI := Pade.identity (14*l) (5*l) (by omega)
  rw [show 14*l-5*l = 9*l by omega] at hI
  let A : ℤ := mainPart (14*l) (5*l)
  let W : ℤ := remainder (14*l) (5*l)
  have hx' : (x : ℤ) = 8^(9*l)*U := by exact_mod_cast hx
  have hy' : (9 : ℤ)^(9*l) ∣ (y : ℤ) := by exact_mod_cast hy
  have hf : (9 : ℤ)^(9*l) ∣ (-1 : ℤ)^(5*l) * (Nat.dist x y * A + U * W) := by
    rw [mul_add, ← mul_assoc, ← hs, sub_mul, hx']
    convert dvd_sub (dvd_mul_of_dvd_right hI (U : ℤ)) (dvd_mul_of_dvd_left hy' A)
      using 1
    dsimp [A, W]
    ring
  have hd : (9 : ℤ)^(9*l) ∣ Nat.dist x y * A + U * W := by
    rcases neg_one_pow_eq_or ℤ (5*l) with h|h
    · rwa [h, one_mul] at hf
    · rwa [h, neg_one_mul, dvd_neg] at hf
  dsimp [A, W] at hd
  exact_mod_cast hd

private theorem small_certificate {l U x d K : ℕ} (hx : x = 8^(9*l)*U)
    (hd : d ≤ K) (hk : 2*K < 2^(2*l)) (hb : x ≤ 9^(9*l)*K) :
    d * mainPart (14*l) (5*l) + U * remainder (14*l) (5*l) < 9^(9*l) := by
  let A := mainPart (14*l) (5*l)
  let W := remainder (14*l) (5*l)
  apply Nat.lt_of_mul_lt_mul_left
  calc
    2^(2*l) * (d*A + U*W) = d * (2^(2*l)*A) + U * (2^(2*l)*W) := by ring
    _ ≤ K * 9^(9*l) + U * 8^(9*l) :=
      Nat.add_le_add (Nat.mul_le_mul hd (main_small l))
        (Nat.mul_le_mul_left _ (rem_small l))
    _ ≤ K * 9^(9*l) + 9^(9*l)*K := by
      rw [mul_comm U, ← hx]
      exact Nat.add_le_add_left hb _
    _ = 2*K * 9^(9*l) := by ring
    _ < 2^(2*l) * 9^(9*l) := Nat.mul_lt_mul_of_pos_right hk (by positivity)

private theorem size_bound {l a c u v P : ℕ}
    (hmin : min (a/27) (c/18) ≤ l+1)
    (hu : u ≤ 2^(P+10)) (hv : v ≤ 2^(P+10))
    (h : Nat.dist (2^a*u) (3^c*v) ≤ 2^(P+10)) :
    2^a*u ≤ 9^(9*l)*2^(P+70) := by
  rcases (show a ≤ 27*l+54 ∨ c ≤ 18*l+36 by omega) with ha|hc
  · calc
      _ ≤ 2^(27*l+54)*2^(P+10) :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) ha) hu
      _ = 8^(9*l)*2^(P+64) := by
        rw [show (8:ℕ) = 2^3 by decide, ← pow_mul, ← pow_add, ← pow_add]
        congr 1
        omega
      _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _)
        (Nat.pow_le_pow_right (by decide) (by omega))
  · have hy : 3^c*v ≤ 9^(9*l)*2^(P+69) := by
      calc
        _ ≤ 3^(18*l+36)*2^(P+10) :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hc) hv
        _ = 9^(9*l)*(3^36*2^(P+10)) := by
          rw [pow_add, show (9:ℕ) = 3^2 by decide, ← pow_mul,
            show 2*(3^2*l) = 18*l by ring, mul_assoc]
        _ ≤ _ := by
          apply Nat.mul_le_mul_left
          rw [show P+69 = 59+(P+10) by omega, pow_add (2:ℕ) 59]
          exact Nat.mul_le_mul_right _ (by decide)
    have hs : 2^(P+10) ≤ 9^(9*l)*2^(P+69) := by
      rw [← one_mul (2^(P+10))]
      exact Nat.mul_le_mul (show 0 < 9^(9*l) by positivity) (Nat.pow_le_pow_right (by decide) (by omega))
    rw [pow_succ (2:ℕ) (P+69), ← mul_assoc]
    unfold Nat.dist at h
    omega

/-- Large noncoincident binary and ternary multiples with small cofactors
cannot be within one cofactor bound of each other. -/
theorem obstruction {P a c u v : ℕ} (hP : 10000 ≤ P) (ha : 17*P ≤ a) (hc : 11*P ≤ c)
    (hu : 0 < u) (hv : 0 < v) (hu' : u ≤ 2^(P+10)) (hv' : v ≤ 2^(P+10))
    (hd : (2:ℕ)^a*u ≠ 3^c*v) :
    2^(P+10) < Nat.dist (2^a*u) (3^c*v) := by
  by_contra! h
  obtain ⟨l, hle, hge, hs⟩ := select_sign (2^a*u) (3^c*v) (min (a/27) (c/18)) (by omega)
  have h2 : 8^(9*l) ∣ 2^a*u := by
    rw [show (8:ℕ) = 2^3 by decide, ← pow_mul]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega)) _
  have h3 : 9^(9*l) ∣ 3^c*v := by
    rw [show (9:ℕ) = 3^2 by decide, ← pow_mul]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 3 (by norm_num; omega)) _
  obtain ⟨U,hx⟩ := h2
  have hb := size_bound hge hu' hv' h
  have hd' : Nat.dist (2^a*u) (3^c*v) ≤ 2^(P+70) :=
    h.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hk : 2*2^(P+70) < 2^(2*l) := by
    rw [← pow_succ']
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have hz : 0 < 2^a*u ∧ 0 < 3^c*v :=
    ⟨Nat.mul_pos (by positivity) hu, Nat.mul_pos (by positivity) hv⟩
  have hdpos : 0 < Nat.dist (2^a*u) (3^c*v) := by
    unfold Nat.dist
    omega
  have hp := Nat.mul_pos hdpos (Pade.main_pos (14*l) (5*l))
  exact (Nat.not_le_of_lt (small_certificate hx hd' hk hb))
    (Nat.le_of_dvd (Nat.add_pos_left hp _) (certificate hx h3 hs))

end Collatz.Barrier
