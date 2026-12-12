import Collatz.SharpPadeBounds
import Mathlib.Data.Nat.Dist

/-!
# Separation of integer multiples of large powers of two and three

Use the Padé congruence at one of two neighboring scales. Choosing parity
according to the sign of the discrepancy makes the resulting integer a
strictly positive multiple of the modulus. Its two small coefficients
give the contradiction.
-/

namespace Collatz.Barrier.Strong

open Pade

private theorem select_sign (x y k r : ℕ) (hr : (-1 : ℤ)^r = -1) (hk : 0 < k) :
    ∃ l : ℕ, l ≤ k ∧ k ≤ l+1 ∧
      (x : ℤ)-y = (-1 : ℤ)^(r*l) * (Nat.dist x y : ℤ) := by
  have hneg : (-1 : ℤ)^(r*k) = -((-1 : ℤ)^(r*(k-1))) := by
    rw [show r*k = r*(k-1)+r by
      rw [← Nat.mul_succ, show (k-1).succ = k by omega], pow_add, hr, mul_neg_one]
  have hp := neg_one_pow_eq_or ℤ (r*k)
  unfold Nat.dist
  rcases hp with h|h
  · rw [h] at hneg
    have h' : (-1 : ℤ)^(r*(k-1)) = -1 := by omega
    by_cases hy : y ≤ x
    · exact ⟨k, by omega, by omega, by rw [h, one_mul]; omega⟩
    · exact ⟨k-1, by omega, by omega, by rw [h', neg_one_mul]; omega⟩
  · rw [h] at hneg
    have h' : (-1 : ℤ)^(r*(k-1)) = 1 := by omega
    by_cases hy : y ≤ x
    · exact ⟨k-1, by omega, by omega, by rw [h', one_mul]; omega⟩
    · exact ⟨k, by omega, by omega, by rw [h, neg_one_mul]; omega⟩

private theorem certificate {p q N r s U x y : ℕ}
    (hp : N-s = p) (hq : N-r = q) (h₀ : s ≤ N) (hx : x = 8^p*U)
    (hy : 9^q ∣ y)
    (hs : (x : ℤ)-y = (-1 : ℤ)^r * (Nat.dist x y : ℤ)) :
    9^q ∣ Nat.dist x y * mainPart N r s + U * remainder N r s := by
  have hI := Pade.identity N r s h₀
  rw [hp,hq] at hI
  let A : ℤ := mainPart N r s
  let W : ℤ := remainder N r s
  have hx' : (x : ℤ) = 8^p*U := by exact_mod_cast hx
  have hy' : (9 : ℤ)^q ∣ (y : ℤ) := by exact_mod_cast hy
  have hf : (9 : ℤ)^q ∣ (-1 : ℤ)^r * (Nat.dist x y * A + U * W) := by
    rw [mul_add, ← mul_assoc, ← hs, sub_mul, hx']
    convert dvd_sub (dvd_mul_of_dvd_right hI (U : ℤ)) (dvd_mul_of_dvd_left hy' A)
      using 1
    dsimp [A, W]
    ring
  have hd : (9 : ℤ)^q ∣ Nat.dist x y * A + U * W := by
    rcases neg_one_pow_eq_or ℤ r with h|h
    · rwa [h, one_mul] at hf
    · rwa [h, neg_one_mul, dvd_neg] at hf
  dsimp [A, W] at hd
  exact_mod_cast hd

private theorem small_certificate {A W p q M E U x d K G : ℕ}
    (ha : 2^M * A ≤ 9^q) (hw : 2^E * W ≤ 8^p) (hx : x = 8^p*U)
    (hd : 2*d < G*2^M) (hk : 2*K < G*2^E) (hb : x ≤ 9^q*K) :
    d * A + U * W < G*9^q := by
  have h₁ : 2*(d*A) < G*9^q := by
    apply Nat.lt_of_mul_lt_mul_left
    calc
      2^M * (2*(d*A)) = 2*d*(2^M*A) := by ring
      _ ≤ 2*d*9^q := Nat.mul_le_mul_left _ ha
      _ < G*2^M*9^q := Nat.mul_lt_mul_of_pos_right hd (by positivity)
      _ = 2^M*(G*9^q) := by ring
  have h₂ : 2*(U*W) < G*9^q := by
    apply Nat.lt_of_mul_lt_mul_left
    calc
      2^E * (2*(U*W)) = 2*U*(2^E*W) := by ring
      _ ≤ 2*U*8^p := Nat.mul_le_mul_left _ hw
      _ = 2*x := by rw [hx]; ring
      _ ≤ 2*(9^q*K) := Nat.mul_le_mul_left _ hb
      _ = 2*K*9^q := by ring
      _ < G*2^E*9^q := Nat.mul_lt_mul_of_pos_right hk (by positivity)
      _ = 2^E*(G*9^q) := by ring
  omega

private theorem size_bound {p q T R a c u v P : ℕ}
    (hxy : 8^p ≤ 9^q)
    (hh : a ≤ 3*p+T ∨ c ≤ 2*q+R)
    (ht : 3^R ≤ 2^T)
    (hu : u ≤ 2^(P+10)) (hv : v ≤ 2^(P+10))
    (h : Nat.dist (2^a*u) (3^c*v) ≤ 2^(P+10)) :
    2^a*u ≤ 9^q*2^(T+P+11) := by
  rcases hh with ha | hc
  · calc
      _ ≤ 2^(3*p+T)*2^(P+10) :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) ha) hu
      _ = 8^p*2^(T+P+10) := by
        rw [show (8:ℕ) = 2^3 by decide, ← pow_mul, ← pow_add, ← pow_add]
        congr 1
        omega
      _ ≤ _ := Nat.mul_le_mul hxy (Nat.pow_le_pow_right (by decide) (by omega))
  · have hy : 3^c*v ≤ 9^q*2^(T+P+10) := by
      calc
        _ ≤ 3^(2*q+R)*2^(P+10) :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hc) hv
        _ = 9^q*(3^R*2^(P+10)) := by
          rw [pow_add, show (9:ℕ) = 3^2 by decide, ← pow_mul, mul_assoc]
        _ ≤ _ := by
          apply Nat.mul_le_mul_left
          rw [show T+P+10 = T+(P+10) by omega, pow_add (2:ℕ) T]
          exact Nat.mul_le_mul_right _ ht
    have hs : 2^(P+10) ≤ 9^q*2^(T+P+10) := by
      rw [← one_mul (2^(P+10))]
      exact Nat.mul_le_mul (show 0 < 9^q by positivity)
        (Nat.pow_le_pow_right (by decide) (by omega))
    rw [pow_succ (2:ℕ) (T+P+10), ← mul_assoc]
    unfold Nat.dist at h
    omega

/-- The main coefficient and the remainder may have different size bounds.
A common factor prime to three improves both bounds at once. `H` budgets
the discrepancy and `P+10` budgets the two multipliers. -/
theorem split_obstruction {P a c u v : ℕ} (N r s p q T R M E H k : ℕ)
    (hn : s ≤ N) (hp : N-s = p) (hq : N-r = q)
    (hs : (-1:ℤ)^r = -1) (hxy : 8^p ≤ 9^q) (ht : 3^R ≤ 2^T)
    (hM : ∀ l : ℕ, 2^(M*l) * mainPart (N*l) (r*l) (s*l) ≤ 9^(q*l))
    (hE : ∀ l : ℕ, 2^(E*l) * remainder (N*l) (r*l) (s*l) ≤ 8^(p*l))
    (hk : 0 < k) (hH : H ≤ P+10)
    (hscale : ∀ l, l ≤ k → k ≤ l+1 →
      3*(p*l) ≤ a ∧ 2*(q*l) ≤ c ∧ (a ≤ 3*(p*l)+T ∨ c ≤ 2*(q*l)+R) ∧
      ∃ j G : ℕ, 2^j ≤ G ∧ Nat.Coprime G 3 ∧
        G ∣ mainPart (N*l) (r*l) (s*l) ∧ G ∣ remainder (N*l) (r*l) (s*l) ∧
        H+1 < j+M*l ∧ T+P+12 < j+E*l)
    (hu : u ≤ 2^(P+10)) (hv : v ≤ 2^(P+10)) (hd : (2:ℕ)^a*u ≠ 3^c*v) :
    2^H < Nat.dist (2^a*u) (3^c*v) := by
  by_contra! h
  obtain ⟨l, hle, hge, hsign⟩ := select_sign (2^a*u) (3^c*v) k r hs hk
  obtain ⟨ha, hc, hh, j, G, hG, hcop, hA, hW, hl, hl'⟩ := hscale l hle hge
  have h2 : 8^(p*l) ∣ 2^a*u := by
    rw [show (8:ℕ) = 2^3 by decide, ← pow_mul]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 ha) _
  have h3 : 9^(q*l) ∣ 3^c*v := by
    rw [show (9:ℕ) = 3^2 by decide, ← pow_mul]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 3 hc) _
  obtain ⟨U,hx⟩ := h2
  have hb := size_bound (p := p*l) (q := q*l)
    (by rw [pow_mul, pow_mul]; exact Nat.pow_le_pow_left hxy _) hh ht hu hv
    (h.trans (Nat.pow_le_pow_right (by decide) hH))
  have hd' : 2*Nat.dist (2^a*u) (3^c*v) < G*2^(M*l) := by
    apply lt_of_le_of_lt (Nat.mul_le_mul_left _ h)
    rw [← pow_succ']
    apply lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) hl)
    rw [pow_add]
    exact Nat.mul_le_mul_right _ hG
  have hK : 2*2^(T+P+11) < G*2^(E*l) := by
    rw [← pow_succ']
    apply lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) hl')
    rw [pow_add _ j]
    exact Nat.mul_le_mul_right _ hG
  have hp' : N*l-s*l = p*l := by rw [← Nat.sub_mul, hp]
  have hq' : N*l-r*l = q*l := by rw [← Nat.sub_mul, hq]
  have hpos := Nat.mul_pos (Nat.dist_pos_of_ne hd) (Pade.main_pos (N*l) (r*l) (s*l))
  have hcop' : Nat.Coprime G (9^(q*l)) := (hcop.pow_right 2).pow_right _
  exact (Nat.not_le_of_lt (small_certificate (hM l) (hE l) hx hd' hK hb))
    (Nat.le_of_dvd (Nat.add_pos_left hpos _) (hcop'.mul_dvd_of_dvd_of_dvd
      (dvd_add (dvd_mul_of_dvd_right hA _) (dvd_mul_of_dvd_right hW _))
      (certificate hp' hq' (Nat.mul_le_mul_right _ hn) hx h3 hsign)))

/-- Parameterized separation via a signed coefficient and two scale estimates.
At the chosen scale, the binary and ternary exponents cover `8^(p*l)` and
`9^(q*l)`. One excess is small, bounding the size of the other multiple. -/
theorem obstruction_of_bounds {P a c u v : ℕ} (N r s p q T R B k : ℕ)
    (hn : s ≤ N) (hp : N-s = p) (hq : N-r = q)
    (hs : (-1:ℤ)^r = -1) (hxy : 8^p ≤ 9^q) (ht : 3^R ≤ 2^T)
    (hM : ∀ l : ℕ, 2^(B*l) * mainPart (N*l) (r*l) (s*l) ≤ 9^(q*l))
    (hE : ∀ l : ℕ, 2^(B*l) * remainder (N*l) (r*l) (s*l) ≤ 8^(p*l))
    (hk : 0 < k)
    (hscale : ∀ l, l ≤ k → k ≤ l+1 →
      3*(p*l) ≤ a ∧ 2*(q*l) ≤ c ∧ (a ≤ 3*(p*l)+T ∨ c ≤ 2*(q*l)+R) ∧
      T+P+12 < B*l)
    (_hu : 0 < u) (_hv : 0 < v)
    (hu : u ≤ 2^(P+10)) (hv : v ≤ 2^(P+10)) (hd : (2:ℕ)^a*u ≠ 3^c*v) :
    2^(P+10) < Nat.dist (2^a*u) (3^c*v) := by
  refine split_obstruction N r s p q T R B B (P+10) k hn hp hq hs hxy ht hM hE hk
    (le_refl _) ?_ hu hv hd
  intro l hl hl'
  obtain ⟨ha, hc, hh, hm⟩ := hscale l hl hl'
  exact ⟨ha, hc, hh, 0, 1, le_refl _, by decide, one_dvd _, one_dvd _, by omega, by omega⟩

/-- The asymmetric choice of degrees lowers both exponent thresholds. -/
theorem obstruction {P a c u v : ℕ} (hP : 10000 ≤ P) (ha : 11*P ≤ a) (hc : 7*P ≤ c)
    (hu : 0 < u) (hv : 0 < v) (hu' : u ≤ 2^(P+10)) (hv' : v ≤ 2^(P+10))
    (hd : (2:ℕ)^a*u ≠ 3^c*v) :
    2^(P+10) < Nat.dist (2^a*u) (3^c*v) :=
  obstruction_of_bounds 57 21 19 38 36 229 144 11 (min (a/114) (c/72))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    Pade.main_small Pade.rem_small (by omega) (by intros; omega) hu hv hu' hv' hd

end Collatz.Barrier.Strong
