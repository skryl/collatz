import Collatz.PairDescent
import Collatz.PairSchedule
import Collatz.PairTail

/-!
# Positive merger probability at every fixed diffusive distance

A bounded multiple of the square root of the time horizon can be
traversed in a fixed number of descent stages with probability bounded
away from zero. Reserve half the horizon for the final merger once
the two counts agree. The estimate is uniform over polynomial offsets.
-/

namespace Collatz.Pair

/-- Absorption is permanent. -/
theorem fair_alive_mono {m n : ℕ} (h : m ≤ n) (s : State) :
    fair step n alive s ≤ fair step m alive s := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [fair_add]
  apply fair_mono
  intro x
  by_cases hx : x = (0, 0)
  · simp [hx, alive]
  · rw [alive, ite_eq_right hx]
    exact fair_alive_le_one _ _

/-- After a tie, one half of the original horizon gives success at
least 1/2, with an explicit linear loss for a large offset. This error
can be averaged through the random times at which descent stages end. -/
theorem fair_zero_after :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ m : ℕ, n / 2 ≤ m → ∀ s : State, s.1 = 0 →
      fair step m alive s + 1 / 2 ≤ 1 + (1 / (n : ℝ) ^ 6) * moment s := by
  obtain ⟨K, hK, hsmall⟩ := smallOffsets 2 (by decide)
  obtain ⟨n₀, hbits⟩ := exists_offset_bits K hK
  refine ⟨n₀ + 1, ?_⟩
  intro n hn m hm s hs
  have hpos : 0 < n := by omega
  obtain ⟨B, hB, hKB, hpow⟩ := hbits n (by omega)
  rcases s with ⟨k, c⟩
  change k = 0 at hs
  subst k
  by_cases hc : c.natAbs ≤ n ^ 12
  · have h := hsmall B hB c (hc.trans hpow)
    norm_num only [Nat.cast_ofNat] at h
    have hsurv := fair_alive_mono (hKB.trans hm) (0, c)
    have herr := mul_nonneg (show (0 : ℝ) ≤ 1 / (n : ℝ) ^ 6 by positivity)
      (moment_nonneg (0, c))
    linarith only [h, hsurv, herr]
  · have hlarge : (n : ℝ) ^ 6 ≤ moment (0, c) := by
      simp only [moment, z, pow_zero, div_one]
      apply Real.le_sqrt_of_sq_le
      rw [← pow_mul, ← Int.cast_abs, ← Nat.cast_natAbs]
      exact_mod_cast (Nat.le_of_not_ge hc)
    have herr := mul_le_mul_of_nonneg_left hlarge
      (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ) ^ 6)
    rw [one_div, inv_mul_cancel₀ (by positivity)] at herr
    rw [← one_div] at herr
    linarith only [herr, fair_alive_le_one m (0, c)]

private theorem loss_eventually_small (p : ℝ) (hp : 0 < p) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      1 / (n : ℝ) ^ 6 * ((n : ℝ) ^ 4 + n) ≤ p := by
  obtain ⟨n₀, h₀⟩ := exists_nat_gt (2 / p)
  refine ⟨n₀ + 1, ?_⟩
  intro n hn
  have h₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have h₂ : (2 : ℝ) ≤ p * n := (div_le_iff₀' hp).mp
    (h₀.le.trans (by exact_mod_cast (show n₀ ≤ n by omega)))
  rw [one_div, inv_mul_le_iff₀ (by positivity)]
  have h₃ : (n : ℝ) ^ 4 ≤ (n : ℝ) ^ 5 := pow_le_pow_right₀ h₁ (by decide)
  have h₄ : (n : ℝ) ≤ (n : ℝ) ^ 5 := le_self_pow₀ h₁ (by decide)
  linarith only [h₃, h₄, mul_le_mul_of_nonneg_right h₂ (show 0 ≤ (n : ℝ) ^ 5 by positivity)]

/-- A pair starting at a gap at most K times the square root of n and
with normalized square-root offset at most n⁴ merges within n fair steps
with probability at least p, for some p depending only on K. -/
theorem positive_merger (K : ℕ) :
    ∃ p : ℝ, 0 < p ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ s : State,
      (s.1 : ℝ) ≤ K * Real.sqrt n → moment s ≤ (n : ℝ) ^ 4 →
        fair step n alive s ≤ 1 - p := by
  obtain ⟨M, _, n₁, hschedule⟩ := exists_schedule K
  obtain ⟨n₂, hzero⟩ := fair_zero_after
  let p := (1 / 4 : ℝ) * (1 / 3) ^ M
  have hp : 0 < p := by unfold p; positivity
  obtain ⟨n₃, hloss⟩ := loss_eventually_small p hp
  refine ⟨p, hp, n₁ + n₂ + n₃ + 1, ?_⟩
  intro n hn s hs hm
  obtain ⟨L, t, hL, ht, hw, hd, hb⟩ := hschedule n (by omega)
  have hgap : s.1 ≤ M * L := by exact_mod_cast (hs.trans hw)
  have he : (0 : ℝ) ≤ 1 / (n : ℝ) ^ 6 := by positivity
  have h := fair_descent he (by norm_num : (0 : ℝ) ≤ 1 / 2) hL ht hb
    (hzero n (by omega)) n (by omega) s hgap
  have htime : (↑(M * t) : ℝ) ≤ n := by exact_mod_cast (show M * t ≤ n by omega)
  have herr := (mul_le_mul_of_nonneg_left (add_le_add hm htime) he).trans (hloss n (by omega))
  unfold p at herr ⊢
  linarith only [h, herr]

end Collatz.Pair
