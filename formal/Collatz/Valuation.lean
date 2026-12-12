import Mathlib.NumberTheory.Multiplicity

/-!
# Valuations and holding times of the pair process

At a positive gap `k`, an even offset leaves the gap unchanged.
The residual holding time `hold k c` drops by at least one in expectation
on each such step. The next step at an odd offset changes the gap.

The valuation sum on a translated interval is controlled by the valuation
of a factorial and by the number of binary carries in a single addition.
-/

namespace Collatz.Pair

open Finset

/-- Binary valuation of `3^k - 1`. The convention at `k = 0` is zero. -/
def v (k : ℕ) : ℕ := padicValNat 2 (3 ^ k - 1)

@[simp] theorem v_zero : v 0 = 0 := by simp [v]

theorem v_of_odd {k : ℕ} (hk : Odd k) : v k = 1 := by
  have hmod : 3 ^ k % 4 = 3 := by
    obtain ⟨j, rfl⟩ := hk
    rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
    simp
  have hne : 3 ^ k - 1 ≠ 0 := Nat.sub_ne_zero_of_lt (Nat.one_lt_pow hk.pos.ne' (by decide))
  have hlo : 1 ≤ v k := one_le_padicValNat_of_dvd hne (by omega)
  have hhi : ¬ 2 ≤ v k := by
    intro h
    have hd : 4 ∣ 3 ^ k - 1 := (padicValNat_dvd_iff_le (p := 2) hne).mpr h
    omega
  omega

/-- The even case of lifting the exponent, specialized to base three. -/
theorem v_of_even {k : ℕ} (hk : 0 < k) (he : Even k) :
    v k = 2 + padicValNat 2 k := by
  have h := padicValNat.pow_two_sub_one (x := 3) (by decide) (by decide) hk.ne' he
  have hf : padicValNat 2 (3 + 1) = 2 := padicValNat.prime_pow (p := 2) 2
  have ht : padicValNat 2 (3 - 1) = 1 := padicValNat_self (p := 2)
  unfold v
  omega

theorem v_pos {k : ℕ} (hk : 0 < k) : 0 < v k := by
  by_cases he : Even k
  · rw [v_of_even hk he]
    omega
  · rw [v_of_odd (Nat.not_even_iff_odd.mp he)]
    decide

theorem v_le_log (k : ℕ) : v k ≤ 2 + Nat.log 2 k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  by_cases he : Even k
  · rw [v_of_even hk he]
    exact Nat.add_le_add_left (Nat.le_log_of_pow_le (by decide) (Nat.le_of_dvd hk
      pow_padicValNat_dvd)) _
  · rw [v_of_odd (Nat.not_even_iff_odd.mp he)]
    omega

/-! ## Sums on intervals -/

private theorem v_succ_add_half (n : ℕ) :
    v (n + 1) + n / 2 = 1 + (n + 1) / 2 + padicValNat 2 (n + 1) := by
  by_cases he : Even (n + 1)
  · rw [v_of_even (by omega) he]
    rw [Nat.even_iff] at he
    omega
  · rw [v_of_odd (Nat.not_even_iff_odd.mp he)]
    rw [Nat.even_iff] at he
    rw [padicValNat.eq_zero_of_not_dvd (by omega : ¬ 2 ∣ n + 1)]
    omega

private theorem sum_v_factorial (s L : ℕ) :
    (∑ k ∈ Ioc s (s + L), v k) + s / 2 + padicValNat 2 s.factorial =
      L + (s + L) / 2 + padicValNat 2 (s + L).factorial := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hi : Ioc s (s + L + 1) = insert (s + L + 1) (Ioc s (s + L)) := by
      ext k
      simp only [mem_insert, mem_Ioc]
      omega
    have hn : s + L + 1 ∉ Ioc s (s + L) := by simp
    rw [← Nat.add_assoc, hi, sum_insert hn, Nat.factorial_succ,
        padicValNat.mul (Nat.succ_ne_zero _) (Nat.factorial_ne_zero _)]
    have := v_succ_add_half (s + L)
    simp only [Nat.succ_eq_add_one]
    omega

/-- Exact sum on a translated interval. The final term counts the binary
carries in the addition of `s` and `L`. -/
theorem sum_v_eq (s L : ℕ) :
    (∑ k ∈ Ioc s (s + L), v k) + s / 2 =
      L + (s + L) / 2 + padicValNat 2 L.factorial + padicValNat 2 ((s + L).choose L) := by
  have hk : L ≤ s + L := by omega
  have h := sum_v_factorial s L
  rw [← Nat.choose_mul_factorial_mul_factorial hk, Nat.add_sub_cancel,
      padicValNat.mul (mul_ne_zero (Nat.choose_ne_zero hk) (Nat.factorial_ne_zero _))
        (Nat.factorial_ne_zero _),
      padicValNat.mul (Nat.choose_ne_zero hk) (Nat.factorial_ne_zero _)] at h
  omega

/-- On a translated interval the additional carry cost is at most the
integer binary logarithm of the right endpoint. -/
theorem sum_v_le (s L : ℕ) :
    (∑ k ∈ Ioc s (s + L), v k) ≤ 2 * L + (L + 1) / 2 + Nat.log 2 (s + L) := by
  have hc : padicValNat 2 ((s + L).choose L) ≤ Nat.log 2 (s + L) := by
    rw [padicValNat_choose (by omega) (Nat.lt_succ_self _)]
    exact (card_filter_le _ _).trans (by rw [Nat.card_Ico]; omega)
  have hf := padicValNat_factorial_le 2 L
  have h := sum_v_eq s L
  omega

theorem sum_v_le_log2 (s L : ℕ) :
    (∑ k ∈ Ioc s (s + L), v k) ≤ 3 * L + (s + L + 1).log2 := by
  rw [Nat.log2_eq_log_two]
  have := sum_v_le s L
  have hm := Nat.log_mono_right (b := 2) (Nat.le_succ (s + L))
  rw [Nat.succ_eq_add_one] at hm
  omega

/-- Starting at one there is no carry cost. -/
theorem sum_v_initial_le (L : ℕ) : (∑ k ∈ Ioc 0 L, v k) ≤ 2 * L + L / 2 := by
  have h := sum_v_eq 0 L
  simp at h
  have hf := padicValNat_factorial_le 2 L
  omega

/-- A level with valuation `v k` costs at most `v k + 1` holds in expectation,
followed by one move. The sum of these bounds through level `L` is at most
`9 * L / 2`. -/
theorem sum_holding_initial_le (L : ℕ) :
    2 * (∑ k ∈ Ioc 0 L, (v k + 2)) ≤ 9 * L := by
  rw [sum_add_distrib, sum_const, Nat.card_Ioc, smul_eq_mul]
  have := sum_v_initial_le L
  omega

theorem sum_holding_le (s L : ℕ) :
    2 * (∑ k ∈ Ioc s (s + L), (v k + 2)) ≤ 9 * L + 1 + 2 * Nat.log 2 (s + L) := by
  rw [sum_add_distrib, sum_const, Nat.card_Ioc, smul_eq_mul]
  have := sum_v_le s L
  omega

/-! ## One-step estimates for the residual holding time -/

/-- For positive `k`, the potential equals the binary valuation of the offset
below level `v k`. At or above that level, including the zero offset, it is
`v k + 1`. Odd offsets have no remaining hold. -/
def hold (k : ℕ) (c : ℤ) : ℕ :=
  if c % 2 = 0 then
    if (2 : ℤ) ^ v k ∣ c then v k + 1 else padicValInt 2 c
  else 0

@[simp] theorem hold_odd (k : ℕ) {c : ℤ} (hc : c % 2 ≠ 0) : hold k c = 0 := by
  simp [hold, hc]

@[simp] theorem hold_zero (k : ℕ) : hold k 0 = v k + 1 := by simp [hold]

theorem hold_of_dvd {k : ℕ} {c : ℤ} (hk : 0 < k) (hd : (2 : ℤ) ^ v k ∣ c) :
    hold k c = v k + 1 := by
  have he : (2 : ℤ) ∣ c :=
    (show (2 : ℤ) ∣ 2 ^ v k by simpa using pow_dvd_pow (2 : ℤ) (v_pos hk)).trans hd
  simp [hold, Int.emod_eq_zero_of_dvd he, hd]

private theorem int_pow_two_dvd_iff (r : ℕ) (c : ℤ) :
    (2 : ℤ) ^ r ∣ c ↔ c = 0 ∨ r ≤ padicValInt 2 c := by
  simpa only [Nat.cast_ofNat] using padicValInt_dvd_iff (p := 2) r c

theorem hold_le (k : ℕ) (c : ℤ) : hold k c ≤ v k + 1 := by
  unfold hold
  split
  · split
    · exact le_rfl
    · rename_i h
      rw [int_pow_two_dvd_iff] at h
      omega
  · exact Nat.zero_le _

theorem hold_of_lt {k : ℕ} {c : ℤ} (hc : c ≠ 0) (h : padicValInt 2 c < v k) :
    hold k c = padicValInt 2 c := by
  by_cases he : c % 2 = 0
  · simp [hold, he, int_pow_two_dvd_iff, hc, h.not_ge]
  · rw [hold_odd k he, padicValInt.eq_zero_of_not_dvd]
    exact (by omega : ¬ (2 : ℤ) ∣ c)

/-- Not divisible at a level at most `v k` forces a strictly lower hold. -/
theorem hold_lt_of_not_dvd {k r : ℕ} {c : ℤ} (hr : r ≤ v k)
    (h : ¬ (2 : ℤ) ^ r ∣ c) : hold k c < r := by
  rw [int_pow_two_dvd_iff, not_or, not_le] at h
  rw [hold_of_lt h.1 (lt_of_lt_of_le h.2 hr)]
  exact h.2

private theorem nat_cast_diff (k : ℕ) :
    ((3 ^ k - 1 : ℕ) : ℤ) = (3 : ℤ) ^ k - 1 := by
  have h : 1 ≤ (3 : ℕ) ^ k := Nat.one_le_pow k 3 (by decide)
  rw [Nat.cast_sub h, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]

theorem v_dvd (k : ℕ) : (2 : ℤ) ^ v k ∣ (3 : ℤ) ^ k - 1 := by
  rw [← nat_cast_diff]
  exact_mod_cast (pow_padicValNat_dvd : (2 : ℕ) ^ v k ∣ 3 ^ k - 1)

theorem v_succ_not_dvd {k : ℕ} (hk : 0 < k) :
    ¬ (2 : ℤ) ^ (v k + 1) ∣ (3 : ℤ) ^ k - 1 := by
  have hn : (3 : ℕ) ^ k - 1 ≠ 0 := Nat.sub_ne_zero_of_lt (Nat.one_lt_pow hk.ne' (by decide))
  rw [← nat_cast_diff]
  exact_mod_cast (pow_succ_padicValNat_not_dvd (p := 2) hn)

private theorem raise_dvd {r : ℕ} {a : ℤ} (h : (2 : ℤ) ^ r ∣ a) :
    (2 : ℤ) ^ (r + 1) ∣ 2 * a := by
  rw [pow_succ']
  exact mul_dvd_mul_left _ h

/-- At a positive gap with an even offset, the sum of the two new holds
plus two is at most twice the old hold. Thus a fair step pays for one hold.
This form avoids truncated subtraction when changing the scalar ring. -/
theorem hold_sum_add_two_le {k : ℕ} {c : ℤ} (hk : 0 < k) (hc : c % 2 = 0) :
    hold k (c / 2) + hold k ((3 * c + 1 - (3 : ℤ) ^ k) / 2) + 2 ≤ 2 * hold k c := by
  let a := c / 2
  let b := (3 * c + 1 - (3 : ℤ) ^ k) / 2
  have hd : (2 : ℤ) ∣ (3 : ℤ) ^ k - 1 :=
    (show (2 : ℤ) ∣ 2 ^ v k by simpa using pow_dvd_pow (2 : ℤ) (v_pos hk)).trans (v_dvd k)
  have ha : 2 * a = c := by unfold a; omega
  have hb : 2 * b = 3 * c + 1 - (3 : ℤ) ^ k := by unfold b; omega
  change hold k a + hold k b + 2 ≤ 2 * hold k c
  by_cases h : (2 : ℤ) ^ v k ∣ c
  · -- If both halves stayed in the high region, 3^k - 1 would be too divisible.
    have hval : hold k c = v k + 1 := hold_of_dvd hk h
    by_cases h₁ : (2 : ℤ) ^ v k ∣ a
    · have h₂ : ¬ (2 : ℤ) ^ v k ∣ b := by
        intro hb'
        apply v_succ_not_dvd hk
        have ha' : (2 : ℤ) ^ (v k + 1) ∣ c := ha ▸ raise_dvd h₁
        rw [show (3 : ℤ) ^ k - 1 = 3 * c - 2 * b by omega]
        exact dvd_sub (dvd_mul_of_dvd_right ha' 3) (raise_dvd hb')
      have hb' := hold_lt_of_not_dvd (k := k) le_rfl h₂
      have ha' := hold_le k a
      omega
    · have ha' := hold_lt_of_not_dvd (k := k) le_rfl h₁
      have hb' := hold_le k b
      omega
  · -- Below the high region both halves drop at least one valuation level.
    have h' := h
    rw [int_pow_two_dvd_iff, not_or, not_le] at h'
    let r := padicValInt 2 c
    have hr : r ≤ v k := h'.2.le
    have hval : hold k c = r := hold_of_lt h'.1 h'.2
    have hbad : ¬ (2 : ℤ) ^ (r + 1) ∣ c := by
      rw [int_pow_two_dvd_iff]
      exact not_or.mpr ⟨h'.1, Nat.not_succ_le_self _⟩
    have h₁ : ¬ (2 : ℤ) ^ r ∣ a := fun h₁ => hbad (ha ▸ raise_dvd h₁)
    have h₂ : ¬ (2 : ℤ) ^ r ∣ b := by
      intro hb'
      have hdiff : (2 : ℤ) ^ (r + 1) ∣ (3 : ℤ) ^ k - 1 :=
        (pow_dvd_pow _ (show r + 1 ≤ v k from h'.2)).trans (v_dvd k)
      have hc' : (2 : ℤ) ^ r ∣ c := (int_pow_two_dvd_iff _ _).mpr (Or.inr le_rfl)
      apply hbad
      have heq : c = 2 * b + ((3 : ℤ) ^ k - 1) - 2 * c := by omega
      exact heq.symm ▸ dvd_sub (dvd_add (raise_dvd hb') hdiff) (raise_dvd hc')
    have ha' := hold_lt_of_not_dvd hr h₁
    have hb' := hold_lt_of_not_dvd hr h₂
    omega

theorem hold_sum_le {k : ℕ} {c : ℤ} (hk : 0 < k) (hc : c % 2 = 0) :
    hold k (c / 2) + hold k ((3 * c + 1 - (3 : ℤ) ^ k) / 2) ≤ 2 * hold k c - 2 := by
  have := hold_sum_add_two_le hk hc
  omega

theorem hold_pos {k : ℕ} {c : ℤ} (hk : 0 < k) (hc : c % 2 = 0) : 0 < hold k c := by
  have := hold_sum_add_two_le hk hc
  omega

/-! ## Checks at zero and negative offsets -/

example : hold 1 0 = 2 := by rw [hold_zero, v_of_odd (k := 1) ⟨0, rfl⟩]

example : hold 2 (-8) = 4 := by
  have hv : v 2 = 3 := by rw [v_of_even (by decide) ⟨1, rfl⟩, padicValNat_self]
  rw [hold_of_dvd (by decide) (by rw [hv]; decide), hv]

example : hold 2 (-2) = 1 := by
  have hv : v 2 = 3 := by rw [v_of_even (by decide) ⟨1, rfl⟩, padicValNat_self]
  have hc : padicValInt 2 (-2) = 1 := padicValNat_self (p := 2)
  rw [hold_of_lt (by decide) (by rw [hv, hc]; decide), hc]

end Collatz.Pair
