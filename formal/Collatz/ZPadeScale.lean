import Collatz.ZPadeBounds
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Quantitative bounds for a band of prime powers

A central binomial estimate closes the recursion after four applications
of the Chebyshev quotient. No prime number theorem or effective threshold
from asymptotic estimates is required.
-/

namespace Collatz.Barrier.Strong.Pade

open Finset Nat

theorem prime_dvd_choose {p n k i : ℕ} (hp : p.Prime) (hi : 0 < i)
    (hk : k ≤ n) (hh : p^i ≤ k % p^i + (n-k) % p^i) : p ∣ n.choose k := by
  rw [hp.dvd_iff_one_le_factorization (choose_ne_zero hk),
    factorization_choose hp hk (by omega : log p n < log p n+i+1)]
  exact Finset.card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_Ico.mpr ⟨hi,by omega⟩,hh⟩⟩

theorem prime_dvd_edge {p n k i : ℕ} (hp : p.Prime) (hi : 0 < i)
    (hn : p^i ≤ n) (hk : k < p^i) (h' : n-k < p^i) : p ∣ n.choose k := by
  refine prime_dvd_choose hp hi (by omega) ?_
  rw [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt h']
  omega

theorem band_exponent {p M N : ℕ} (hp : p.Prime) (h : N ≤ 2*M) :
    log p N ≤ log p M + 1 := by
  by_cases hn : N = 0
  · simp [hn]
  apply Nat.le_of_lt_succ
  apply Nat.log_lt_of_lt_pow hn
  have h₁ := Nat.lt_pow_succ_log_self hp.one_lt M
  rw [pow_succ, mul_comm]
  exact h.trans_lt (Nat.mul_lt_mul_of_le_of_lt hp.two_le h₁ hp.pos)

theorem lcm_mono {M N : ℕ} (h : M ≤ N) : lcmUpto M ∣ lcmUpto N := by
  rw [← factorization_prime_le_iff_dvd (lcmUpto_ne_zero _) (lcmUpto_ne_zero _)]
  intro p hp
  rw [factorization_lcmUpto _ hp, factorization_lcmUpto _ hp]
  exact Nat.log_mono_right h

private theorem halve (n : ℕ) :
    lcmUpto n ≤ 2^n * lcmUpto ((n+1)/2) := by
  have hk : n/2 ≤ n := by omega
  refine le_trans ?_ (Nat.mul_le_mul_right _ (choose_le_two_pow n (n/2)))
  apply Nat.le_of_dvd (Nat.mul_pos (choose_pos hk) (lcmUpto_pos _))
  rw [← factorization_prime_le_iff_dvd (lcmUpto_ne_zero _)
    (mul_ne_zero (choose_ne_zero hk) (lcmUpto_ne_zero _))]
  intro p hp
  rw [factorization_mul (choose_ne_zero hk) (lcmUpto_ne_zero _), Finsupp.add_apply,
    factorization_lcmUpto _ hp, factorization_lcmUpto _ hp]
  rcases le_or_gt (log p n) (log p ((n+1)/2)) with h|h
  · omega
  have h₁ := band_exponent hp (show n ≤ 2*((n+1)/2) by omega)
  have hd : (n+1)/2 < p^(log p n) :=
    lt_of_not_ge (fun h' => h.not_ge (Nat.le_log_of_pow_le hp.one_lt h'))
  have hn : n ≠ 0 := by intro e; simp [e] at h
  have hc := (hp.dvd_iff_one_le_factorization (choose_ne_zero hk)).mp
    (prime_dvd_edge hp (by omega) (Nat.pow_log_le_self _ hn) (by omega) (by omega))
  omega

private theorem crude (n : ℕ) : lcmUpto n ≤ 2^(3*n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ 1
    · interval_cases n <;> simp [Nat.lcmUpto]
    refine (halve n).trans ((Nat.mul_le_mul_left _ (ih ((n+1)/2) (by omega))).trans ?_)
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem reduce_lcm {B n : ℕ} (h : B ≤ 30*n) :
    lcmUpto B ≤ 2^(40*n) * lcmUpto (5*n) :=
  (Nat.le_of_dvd (lcmUpto_pos _) (lcm_mono h)).trans
    ((lcm_le_weight _).trans (Nat.mul_le_mul_right _ (weight_upper _)))

private theorem lcm_bound (B : ℕ) : ∃ b, 300*b ≤ 481*B+52500 ∧ lcmUpto B ≤ 2^b := by
  let u := (B+29)/30
  let v := (u+5)/6
  let w := (v+5)/6
  let x := (w+5)/6
  refine ⟨40*u+(40*v+(40*w+(40*x+3*(5*x)))), by omega, ?_⟩
  have hu := reduce_lcm (show B ≤ 30*u by omega)
  have hv := reduce_lcm (show 5*u ≤ 30*v by omega)
  have hw := reduce_lcm (show 5*v ≤ 30*w by omega)
  have hx := reduce_lcm (show 5*w ≤ 30*x by omega)
  simp only [pow_add]
  exact hu.trans (Nat.mul_le_mul_left _ (hv.trans (Nat.mul_le_mul_left _
    (hw.trans (Nat.mul_le_mul_left _ (hx.trans (Nat.mul_le_mul_left _ (crude _))))))))

/-- The loss of a factor three allows removal of the prime three itself. -/
theorem interval_scale {N B j : ℕ} (hl : 10000 ≤ B) (hN : 2*B ≤ N)
    (hj : 1200*j + 240000 + 1924*B ≤ 795*N) :
    2^j * 3 * lcmUpto B ≤ lcmUpto (N/2) := by
  let n := N/60
  have ha := weight_lower (n := n) (by omega)
  obtain ⟨b,hb,hb'⟩ := lcm_bound B
  refine le_trans ?_ ((weight_le_lcm n).trans
    (Nat.le_of_dvd (lcmUpto_pos _) (lcm_mono (by omega))))
  apply le_of_pow_le_pow_left₀ (by decide : 20 ≠ (0:ℕ)) (Nat.zero_le _)
  apply le_trans _ ha
  have he : 20*(j+2+b) ≤ 796*n := by omega
  have hc : 2^j * 3 * lcmUpto B ≤ 2^(j+2+b) := by
    rw [pow_add, pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by decide)) hb'
  exact (Nat.pow_le_pow_left hc _).trans (by
    rw [← pow_mul,Nat.mul_comm _ 20]
    exact Nat.pow_le_pow_right (by decide) he)

end Collatz.Barrier.Strong.Pade
