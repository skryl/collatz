import Collatz.FactorBound

/-!
# The common divisor supplied by a factorial certificate

The grid calculation and the growth comparison are independent of
the scale. Only one linear inequality remains at the chosen scale.
-/

namespace Collatz.Barrier.Strong.Factor

private theorem loss (N k : ℕ) (hN : 0 < N) (hk : N ≤ 2^k) (n L : ℕ) :
    ((n+1)^L)^N ≤ 2^(L*(N*k+n)) := by
  have ht (t : ℕ) : N*(t+1) ≤ 2^(t+k) := by
    induction t with
    | zero => simpa only [zero_add, Nat.mul_one] using hk
    | succ t ih =>
      have hh : N ≤ N*(t+1) := Nat.le_mul_of_pos_right N (Nat.succ_pos t)
      rw [Nat.succ_add t k, pow_succ, Nat.mul_succ]
      omega
  have h : n+1 ≤ 2^(n/N+k) := by
    apply le_trans _ (ht _)
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul hN).mp (Nat.lt_succ_self _)
  rw [← pow_mul, Nat.mul_comm L, Nat.mul_comm L, pow_mul, pow_mul]
  apply Nat.pow_le_pow_left
  apply le_trans (Nat.pow_le_pow_left h _)
  rw [← pow_mul, Nat.add_mul, Nat.mul_comm k, Nat.mul_comm (n/N)]
  have := Nat.mul_div_le n N
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem Certificate.hasFactorAt (N k : ℕ) (hN : 0 < N) (hk : N ≤ 2^k)
    {H A D J S L : ℕ} {P Q : List ℕ}
    (h : Certificate H A D J S L P Q) : HasFactorAt N (N*k) H A D J S L := by
  intro l j hj
  obtain ⟨G,hg,hg',hm,he⟩ := h.exponential l
  refine ⟨G,?_,hg',hm,he⟩
  have h₁ := Nat.pow_le_pow_left h.growth l
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm D l, pow_mul _ l D,
    pow_mul _ l D] at h₁
  have h₂ := h₁.trans (Nat.pow_le_pow_left hg D)
  rw [mul_pow (G * _)] at h₂
  have h₃ := Nat.le_of_mul_le_mul_right h₂ (Nat.pow_pos (Nat.pow_pos (rate_pos _)))
  have h₄ := Nat.pow_le_pow_left h₃ N
  rw [← pow_mul, ← pow_mul, Nat.mul_comm D, pow_mul _ N D, mul_pow] at h₄
  have h₅ := h₄.trans (Nat.pow_le_pow_left
    (Nat.mul_le_mul_left _ (loss N k hN hk (S*l) L)) _)
  have h₆ : ((2^j)^N*2^(L*(N*k+S*l)))^D ≤
      (G^N * 2^(L*(N*k+S*l)))^D := by
    apply le_trans _ h₅
    rw [← pow_mul, ← pow_add, ← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    convert hj using 1 <;> ring
  have h₇ := (Nat.pow_le_pow_iff_left h.hD.ne').mp h₆
  exact (Nat.pow_le_pow_iff_left hN.ne').mp
    (Nat.le_of_mul_le_mul_right h₇ (by positivity))

theorem Certificate.hasFactor {H A D J S L : ℕ} {P Q : List ℕ}
    (h : Certificate H A D J S L P Q) : HasFactor H A D J S L :=
  h.hasFactorAt 20000 15 (by decide) (by decide)

theorem Certificate.largeFactor {H A D J S L : ℕ} {P Q : List ℕ}
    (h : Certificate H A D J S L P Q) : LargeFactor H A D J S L :=
  h.hasFactorAt 100000000 27 (by decide) (by decide)

end Collatz.Barrier.Strong.Factor
