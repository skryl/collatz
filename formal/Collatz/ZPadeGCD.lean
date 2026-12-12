import Collatz.ZPadeScale
import Collatz.SharpPade

/-!
# A common factor in both coefficients of the Padé identity

Each prime power d in (B,N/2] produces a carry in at least one of
the two binomials of every nonzero summand, when r,s,N-r-s ≤ B.
There is at most one such power of each prime. Taking the ratio of
the two corresponding least common multiples collects these primes.
-/

namespace Collatz.Barrier.Strong.Pade

open Nat Finset

private theorem front {p j i N : ℕ} (hp : p.Prime) (hj : 0 < j)
    (hN : 2*p^j ≤ N) (hi : i < p^j) (hi' : N-i < 2*p^j) :
    p ∣ N.choose i := by
  apply prime_dvd_choose hp hj (by omega)
  rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_sub_mod (show p^j ≤ N-i by omega),
    Nat.mod_eq_of_lt (show N-i-p^j < p^j by omega)]
  omega

private theorem main_dvd {p j N r s B : ℕ} (hp : p.Prime) (hj : 0 < j)
    (hb : B < p^j) (hu : p^j ≤ N/2)
    (hr : r ≤ B) (hs : s ≤ B) (h : N ≤ r+s+B) :
    p ∣ mainPart N r s := by
  unfold mainPart
  apply Finset.dvd_sum
  intro i _
  split
  · next hi =>
    apply dvd_mul_of_dvd_left
    by_cases he : N-i < 2*p^j
    · exact dvd_mul_of_dvd_left (front hp hj (by omega) (by omega) he) _
    · exact dvd_mul_of_dvd_right (prime_dvd_edge hp hj (by omega) (by omega) (by omega)) _
  · exact dvd_zero _

private theorem rem_dvd {p j N r s B : ℕ} (hp : p.Prime) (hj : 0 < j)
    (hb : B < p^j) (hu : p^j ≤ N/2)
    (hr : r ≤ B) (hs : s ≤ B) (h : N ≤ r+s+B) :
    p ∣ remainder N r s := by
  unfold remainder
  apply Finset.dvd_sum
  intro i hi
  have hle := mem_range.mp hi
  split
  · exact dvd_zero _
  · next hi' =>
    apply dvd_mul_of_dvd_left
    by_cases he : i-s-1 < r
    · rw [choose_eq_zero_of_lt he, mul_zero]
      exact dvd_zero _
    by_cases hd : i < 2*p^j
    · apply dvd_mul_of_dvd_left
      rw [← choose_symm (show i ≤ N by omega)]
      exact front hp hj (by omega) (by omega) (by omega)
    · exact dvd_mul_of_dvd_right (prime_dvd_edge hp hj (by omega) (by omega) (by omega)) _

private theorem quotient_dvd {B M t : ℕ} (hb : 0 < B) (hB : B ≤ M) (hm : M ≤ 2*B)
    (ht : ∀ (p : ℕ), p.Prime → ∀ i : ℕ, 0 < i → B < p^i → p^i ≤ M → p ∣ t) :
    lcmUpto M / lcmUpto B ∣ t := by
  by_cases hz : t = 0
  · rw [hz]; exact dvd_zero _
  have hn : 0 < lcmUpto M / lcmUpto B :=
    Nat.div_pos (Nat.le_of_dvd (lcmUpto_pos _) (lcm_mono hB)) (lcmUpto_pos _)
  rw [← factorization_prime_le_iff_dvd hn.ne' hz]
  intro p hp
  rw [factorization_div (lcm_mono hB), Finsupp.tsub_apply, factorization_lcmUpto _ hp,
    factorization_lcmUpto _ hp]
  by_cases he : log p M ≤ log p B
  · omega
  have h₁ := band_exponent hp hm
  have h₂ := Nat.lt_pow_succ_log_self hp.one_lt B
  rw [show (log p B).succ = log p M by omega] at h₂
  have hd := ht p hp (log p M) (by omega) h₂ (Nat.pow_log_le_self _ (by omega))
  have hv := (hp.dvd_iff_one_le_factorization hz).mp hd
  omega

private theorem strip_three {D j : ℕ} (h : 2^j * 3 ≤ D) (he : D.factorization 3 ≤ 1) :
    ∃ G : ℕ, 2^j ≤ G ∧ G.Coprime 3 ∧ G ∣ D := by
  by_cases hd : 3 ∣ D
  · have hg : 2^j ≤ D/3 := (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr h
    refine ⟨D/3,hg,?_,Nat.div_dvd_of_dvd hd⟩
    apply Nat.Coprime.symm
    rw [Nat.prime_three.coprime_iff_not_dvd,
      Nat.prime_three.dvd_iff_one_le_factorization (ne_of_gt ((Nat.two_pow_pos j).trans_le hg)),
      factorization_div hd, Finsupp.tsub_apply, Nat.Prime.factorization_self Nat.prime_three]
    omega
  · exact ⟨D,(Nat.le_mul_of_pos_right _ (by decide : 0 < 3)).trans h,
      (Nat.prime_three.coprime_iff_not_dvd.mpr hd).symm,dvd_refl _⟩

/-- A power-saving divisor common to both coefficients, coprime to three. -/
theorem large_divisor_general {N r s B j : ℕ} (hl : 10000 ≤ B)
    (hN : 2*B ≤ N) (hr : r ≤ B) (hs : s ≤ B) (h : N ≤ r+s+B)
    (hj : 1200*j + 240000 + 1924*B ≤ 795*N) :
    ∃ G : ℕ, 2^j ≤ G ∧ G.Coprime 3 ∧ G ∣ mainPart N r s ∧ G ∣ remainder N r s := by
  have hb : 0 < B := by omega
  have hB : B ≤ N/2 := by omega
  have hm : N/2 ≤ 2*B := by omega
  have hD := (Nat.le_div_iff_mul_le (lcmUpto_pos B)).mpr (interval_scale hl hN hj)
  have he : (lcmUpto (N/2) / lcmUpto B).factorization 3 ≤ 1 := by
    rw [factorization_div (lcm_mono hB), Finsupp.tsub_apply,
      factorization_lcmUpto _ Nat.prime_three, factorization_lcmUpto _ Nat.prime_three]
    have := band_exponent Nat.prime_three hm
    omega
  obtain ⟨G,hg,hg',hd⟩ := strip_three hD he
  exact ⟨G,hg,hg',hd.trans (quotient_dvd hb hB hm fun _ hp _ hi h₁ h₂ =>
      main_dvd hp hi h₁ h₂ hr hs h),
    hd.trans (quotient_dvd hb hB hm fun _ hp _ hi h₁ h₂ =>
      rem_dvd hp hi h₁ h₂ hr hs h)⟩

/-- For the original parameters (57,21,19) this gives four further
binary digits per unit of scale. -/
theorem large_divisor {l : ℕ} (hl : 10000 ≤ l) :
    ∃ G : ℕ, 2^(4*l) ≤ G ∧ G.Coprime 3 ∧ G ∣ mainPart (57*l) (21*l) (19*l) ∧
      G ∣ remainder (57*l) (21*l) (19*l) :=
  large_divisor_general (B := 21*l) (by omega) (by omega) le_rfl (by omega) (by omega) (by omega)

end Collatz.Barrier.Strong.Pade
