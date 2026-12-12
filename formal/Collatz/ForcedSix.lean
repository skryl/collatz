import Collatz.ForcedRemainder

/-!
# A positive lower fraction of inverse errors within six bits of the optimal time
-/

namespace Collatz.Carry.Forced

open Finset Function Filter Topology
open scoped Classical

/-- Depths 1 through N at which six extra bits always suffice. -/
noncomputable def goodCount (N : ℕ) : ℕ :=
  ((range N).filter fun n => bitsNeeded (n+1) ≤ worst (n+1)+6).card

private noncomputable def V (j : ℕ) := max (allowance j) (8*2^worst j)

private theorem low (j : ℕ) : 8*2^worst j ≤ V j := le_max_right _ _
private theorem high (j : ℕ) : allowance j ≤ V j := le_max_left _ _

private theorem bad {j : ℕ} (h : ¬bitsNeeded j ≤ worst j+6) :
    V j = allowance j := max_eq_left (le_of_not_gt (mt six_of_small h))

private theorem slow {n : ℕ} (h : ¬bitsNeeded (n+1) ≤ worst (n+1)+6) :
    8*V (n+1) ≤ 25*V n := by
  rw [bad h,allowance]
  have := low n
  have := high n
  omega

private theorem step (n : ℕ) : V (n+1) ≤ 16*V n := by
  apply max_le
  · rw [allowance]
    have := low n
    have := high n
    omega
  · have h := Nat.pow_le_pow_right (n := 2) (by decide) (cost_step n)
    rw [pow_add] at h
    have := low n
    omega

/-- When successive depths both fail, the powers of two governing
the two estimates must differ by an integral power of two. -/
private theorem pair {n : ℕ}
    (h : ¬bitsNeeded (n+1) ≤ worst (n+1)+6)
    (h' : ¬bitsNeeded (n+2) ≤ worst (n+2)+6) :
    31 * V (n+2) ≤ 300 * V n := by
  have h₁ := slow h
  have h₂ := low n
  rcases lt_or_ge (worst (n+1)) (worst n+2) with hs|hs
  · have hh := Nat.pow_le_pow_right (n := 2) (by decide)
      (show worst (n+1) ≤ worst n+1 by omega)
    rw [pow_succ] at hh
    rw [bad h',allowance]
    have := high (n+1)
    omega
  · have hh := Nat.pow_le_pow_right (n := 2) (by decide) hs
    rw [pow_add] at hh
    have h₃ := low (n+1)
    have h₄ := high n
    have h₅ : 8*V (n+2) ≤ 25*V (n+1) := slow h'
    have he : V (n+1) = 3*allowance n + 2^worst n := by rw [bad h, allowance]
    omega

private theorem plus_good (n : ℕ) (h : bitsNeeded (n+1) ≤ worst (n+1)+6) :
    goodCount (n+1) = goodCount n + 1 := by
  simp [goodCount,range_add_one,filter_insert,h]

private theorem plus_bad (n : ℕ) (h : ¬bitsNeeded (n+1) ≤ worst (n+1)+6) :
    goodCount (n+1) = goodCount n := by
  simp [goodCount,range_add_one,filter_insert,h]

private theorem base : bitsNeeded 1 ≤ worst 1+6 := by
  have h : worst 0 = 0 := Nat.eq_zero_of_le_zero (worst_le_four 0)
  apply six_of_small
  rw [allowance, allowance,h,pow_zero]
  have hp : 0 < 2^worst 1 := by positivity
  omega

private theorem bound_of_mul {a b c d l : ℕ} (ha : 0 < a) (h : a*c ≤ b*d)
    (hb : b^80 ≤ a^80*2^l) : c^80 ≤ 2^l*d^80 := by
  apply le_of_mul_le_mul_left _ (show 0 < a^80 by positivity)
  rw [← mul_pow,← mul_assoc]
  exact (Nat.pow_le_pow_left h 80).trans (by rw [mul_pow]; exact Nat.mul_le_mul_right _ hb)

private theorem paired (n : ℕ) :
    V (n+2)^80 ≤ 2^(262+190*(goodCount (n+2)-goodCount n)) * V n^80 := by
  have h₁ := step n
  have h₂ : V (n+2) ≤ 16*V (n+1) := step (n+1)
  by_cases hx : bitsNeeded (n+1) ≤ worst (n+1)+6
  · by_cases hy : bitsNeeded (n+2) ≤ worst (n+2)+6
    · change V (n+2)^80 ≤ 2^(262+190*(goodCount (n+1+1)-goodCount n))*V n^80
      rw [plus_good (n+1) hy,plus_good n hx,show goodCount n + 1 + 1 - goodCount n = 2 by omega]
      exact bound_of_mul (a := 1) (b := 256) (by decide) (by omega) (by decide +kernel)
    · have hs : 8*V (n+2) ≤ 25*V (n+1) := slow hy
      change V (n+2)^80 ≤ 2^(262+190*(goodCount (n+1+1)-goodCount n))*V n^80
      rw [plus_bad (n+1) hy,plus_good n hx,Nat.add_sub_cancel_left]
      exact bound_of_mul (a := 1) (b := 50) (by decide) (by omega) (by decide +kernel)
  · by_cases hy : bitsNeeded (n+2) ≤ worst (n+2)+6
    · have hs := slow hx
      change V (n+2)^80 ≤ 2^(262+190*(goodCount (n+1+1)-goodCount n))*V n^80
      rw [plus_good (n+1) hy,plus_bad n hx,Nat.add_sub_cancel_left]
      exact bound_of_mul (a := 1) (b := 50) (by decide) (by omega) (by decide +kernel)
    · change V (n+2)^80 ≤ 2^(262+190*(goodCount (n+1+1)-goodCount n))*V n^80
      rw [plus_bad (n+1) hy,plus_bad n hx,Nat.sub_self]
      exact bound_of_mul (by decide) (pair hx hy) (by decide +kernel)

private theorem global_bound (N : ℕ) :
    V N ^ 80 ≤ 2 ^ (240+131*N+190*goodCount N) := by
  have hv : V 0 = 8 := by
    rw [V,allowance,Nat.eq_zero_of_le_zero (worst_le_four 0)]
    decide
  have hc : goodCount 0 = 0 := by simp [goodCount]
  induction N using Nat.strong_induction_on with
  | h N ih =>
    match N with
    | 0 => rw [hv,hc]; decide +kernel
    | 1 =>
      have h := step 0
      rw [hv] at h
      rw [plus_good 0 base,hc]
      exact (Nat.pow_le_pow_left h 80).trans (by decide +kernel)
    | n+2 =>
      have hg : goodCount n ≤ goodCount (n+2) := by
        apply card_le_card
        exact filter_subset_filter _ (range_mono (by omega))
      exact (paired n).trans (by
        apply (Nat.mul_le_mul_left _ (ih n (by omega))).trans
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega))

/-- For every N > 0 more than one depth in 554, counted through N,
admits a uniform inverse numerator with at most six extra bits. -/
theorem six_bits {N : ℕ} (hN : 0 < N) : N < 554 * goodCount N := by
  have hl : 80*worst N ≤ 131*N + 190*goodCount N := by
    have ht := (Nat.pow_le_pow_left (low N) 80).trans (global_bound N)
    rw [show 8 = (2:ℕ)^3 by decide, ← pow_add, ← pow_mul,
      Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at ht
    omega
  obtain ⟨κ,hκ,_,he,_,hw,_⟩ := worst_endpoint
  have hr := (root_bounds (by linarith : 1 < κ) he).1.trans (hw N hN)
  have hx := (lt_div_iff₀ (by positivity : (0:ℝ) < N)).mp hr
  have he' : (111532:ℝ)*N < 67933*worst N := by linarith only [hx]
  have he'' : 111532*N < 67933*worst N := by exact_mod_cast he'
  omega

end Collatz.Carry.Forced
