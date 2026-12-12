import Collatz.Coverage

/-!
# Integer scales for a quadratic merger budget

Round the square root of the larger of the width parameter and a
square-root time allowance. The integer quotient for a stage length
then fits the time budget while retaining the quadratic exponent.
-/

namespace Collatz

private theorem schedule_square {n : ℕ} (hn : 0 < n) :
    n ≤ (n.sqrt + 1)^2 ∧ (n.sqrt + 1)^2 ≤ 4 * n := by
  have hs : 1 ≤ n.sqrt := Nat.le_sqrt'.mpr hn
  constructor
  · exact (Nat.lt_succ_sqrt' n).le
  calc
    _ ≤ (2 * n.sqrt)^2 := Nat.pow_le_pow_left (by omega) _
    _ = 4 * (n.sqrt ^ 2) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.sqrt_le' n)

private theorem schedule_cost {k w D a b : ℕ} (hk : 0 < k) (ha : 0 < a) (hd : 0 < D)
    (hbig : 128 ≤ b) (hb : b = k / (D * a))
    (hsq : a^2 ≤ 16 * (w^2 + 4*k)) :
    1 + a / b ≤ (1 + 160 * D) * (1 + w^2 / k) := by
  have htime : k ≤ 2 * b * (D * a) := by
    have hlt := (Nat.div_lt_iff_lt_mul (Nat.mul_pos hd ha)).mp
      (show k / (D * a) < b + 1 by omega)
    exact hlt.le.trans (Nat.mul_le_mul_right _ (by omega))
  have hw : w^2 ≤ (w^2 / k + 1) * k :=
    ((Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self _)).le
  have hr : a / b ≤ 32 * D * (w^2 / k + 5) := by
    apply Nat.le_of_mul_le_mul_right _ hk
    calc
      _ ≤ a / b * (2 * b * (D * a)) := Nat.mul_le_mul_left _ htime
      _ = 2 * D * ((a / b * b) * a) := by ring
      _ ≤ 2 * D * (a * a) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _))
      _ ≤ 2 * D * (16 * (w^2 + 4*k)) := Nat.mul_le_mul_left _ (by rwa [← sq])
      _ ≤ 2 * D * (16 * ((w^2 / k + 1) * k + 4*k)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right hw _))
      _ = _ := by ring
  nlinarith only [hr, Nat.zero_le (D * (w ^ 2 / k)), Nat.zero_le (w ^ 2 / k)]

/-- The allocated stage length fits the time budget, while its cost
is at most a constant times one plus the squared width divided by time. -/
theorem quadratic_schedule (C P₀ q : ℕ) (hC : 0 < C) (hq : 0 < q) :
    ∃ Q R k₀ : ℕ, 0 < Q ∧ 0 < R ∧ ∀ k ≥ k₀, ∀ w : ℕ, Q*w ≤ k →
      ∃ P b : ℕ, P₀ ≤ P ∧ 128 ≤ b ∧ b ≤ P^2 ∧ w ≤ P^2 ∧
        C*b*P^2 ≤ k/q ∧ C*(1+P^2/b) ≤ R*(1+w^2/k) := by
  let D := q*C
  let Q := 512*D
  have hD : 0 < D := Nat.mul_pos hq hC
  have hQ : 0 < Q := by unfold Q; positivity
  refine ⟨Q, C*(1+160*D), (2*Q)^2+(P₀^2)^2+1, hQ, by positivity, ?_⟩
  intro k hk w hw
  have hk' : 0 < k := by omega
  have hroot : 2*Q ≤ k.sqrt := Nat.le_sqrt'.mpr (by omega)
  have hmin : P₀^2 ≤ k.sqrt := Nat.le_sqrt'.mpr (by omega)
  let s := max w (k.sqrt+1)
  let P := s.sqrt+1
  let b := k/(D*P^2)
  have hs : 0 < s := by unfold s; omega
  have hp : 0 < P := by unfold P; omega
  have hslo : k.sqrt+1 ≤ s := le_max_right _ _
  have hwlo : w ≤ s := le_max_left _ _
  have hPs : s ≤ P^2 := (schedule_square hs).1
  have hPs' : P^2 ≤ 4*s := (schedule_square hs).2
  have hcap : Q*s ≤ k := by
    rcases le_total w (k.sqrt+1) with h|h
    · rw [show s=k.sqrt+1 from max_eq_right h]
      calc
        _ ≤ Q*(2*k.sqrt) := Nat.mul_le_mul_left _ (by omega)
        _ = (2*Q)*k.sqrt := by ring
        _ ≤ k.sqrt*k.sqrt := Nat.mul_le_mul_right _ hroot
        _ ≤ _ := by rw [← sq]; exact Nat.sqrt_le' k
    · rw [show s=w from max_eq_left h]
      exact hw
  have hbig : 128 ≤ b := by
    apply (Nat.le_div_iff_mul_le (show 0 < D*P^2 by positivity)).mpr
    calc
      _ ≤ 128 * (D*(4*s)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hPs')
      _ = Q*s := by unfold Q; ring
      _ ≤ _ := hcap
  have hsmall : b * (D*P^2) ≤ k := Nat.div_mul_le_self _ _
  have hbound : b ≤ P^2 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < P^2 by positivity)
    calc
      _ ≤ b*(D*P^2) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hD)
      _ ≤ k := hsmall
      _ ≤ (k.sqrt+1)^2 := (schedule_square hk').1
      _ ≤ (P^2)^2 := Nat.pow_le_pow_left (hslo.trans hPs) 2
      _ = _ := sq _
  have hs2 : s^2 ≤ w^2 + 4*k := by
    rcases le_total w (k.sqrt + 1) with h|h
    · rw [show s = k.sqrt+1 from max_eq_right h]
      exact (schedule_square hk').2.trans (Nat.le_add_left _ _)
    · rw [show s=w from max_eq_left h]
      exact Nat.le_add_right _ _
  have hsq : (P^2)^2 ≤ 16*(w^2 + 4*k) := by
    calc
      _ ≤ (4*s)^2 := Nat.pow_le_pow_left hPs' 2
      _ = 16*s^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hs2
  have hP0 : P₀ ≤ s.sqrt := Nat.le_sqrt'.mpr (by omega)
  refine ⟨P,b, by unfold P; omega,hbig,hbound,hwlo.trans hPs,?_,?_⟩
  · apply (Nat.le_div_iff_mul_le hq).mpr
    calc
      _ = b*(D*P^2) := by unfold D; ring
      _ ≤ k := hsmall
  · rw [mul_assoc C (1+160*D)]
    exact Nat.mul_le_mul_left _ (schedule_cost hk' (by positivity) hD hbig rfl hsq)

end Collatz
