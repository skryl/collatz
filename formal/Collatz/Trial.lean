import Collatz.TrialReserve

/-!
# Comparing a stopped family with its extreme paths
-/

namespace Collatz.Block

open Pair

theorem fused_fair_nonneg (n : ℕ) (S : Family) : 0 ≤ fair advance n fused S := by
  apply fair_nonneg
  intro U
  unfold fused
  split <;> norm_num

/-- The amount that can be credited to the current state. A large offset
at a stop is paid for by the second term, including early stops. -/
private noncomputable def credit (P m n t j : ℕ) (K : ℝ) (S : Family) : ℝ :=
  (P:ℝ)^12 * fair advance (t+n) fused S + K * reserve m t j S

private theorem credit_nonneg (P m n t j : ℕ) {K : ℝ} (hK : 0 ≤ K) (S : Family) :
    0 ≤ credit P m n t j K S :=
  add_nonneg (mul_nonneg (by positivity) (fused_fair_nonneg _ _))
    (mul_nonneg hK (reserve_nonneg _ _ _ _))

private theorem credit_step (P m n t j : ℕ) {K : ℝ} (hK : 0 ≤ K) (S : Family)
    (hc : S.card ≤ m) :
    (credit P m n t (j-1) K (advance S false) +
      credit P m n t (j-1) K (advance S true)) / 2 ≤ credit P m n (t+1) j K S := by
  unfold credit
  rw [Nat.succ_add, fair_succ]
  linarith only [mul_le_mul_of_nonneg_left (reserve_step t j S hc) hK]

private theorem credit_paid {P m n t j : ℕ} {K : ℝ} (hK : 0 ≤ K) (S : Family)
    (hd : K ≤ fair advance n fused S ∨ (P:ℝ)^12 ≤ reserve m t j S) :
    (P:ℝ)^12 * K ≤ credit P m n t j K S := by
  unfold credit
  rcases hd with h|h
  · have hh := fair_fused_mono (show n ≤ t+n by omega) S
    exact (mul_le_mul_of_nonneg_left (h.trans hh) (by positivity)).trans
      (le_add_of_nonneg_right (mul_nonneg hK (reserve_nonneg _ _ _ _)))
  · rw [mul_comm _ K]
    exact (mul_le_mul_of_nonneg_left h hK).trans
      (le_add_of_nonneg_left (mul_nonneg (by positivity) (fused_fair_nonneg _ _)))

private noncomputable def exitCredit (P lo hi t : ℕ) (K : ℝ) (s : Pair.State) : ℝ :=
  (P:ℝ)^12 * K * fair (exitStep lo hi) t (atMost lo) s

private theorem exitCredit_le (P lo hi t : ℕ) {K : ℝ} (hK : 0 ≤ K) (s : Pair.State) :
    exitCredit P lo hi t K s ≤ (P:ℝ)^12 * K := by
  apply mul_le_of_le_one_right (by positivity)
  apply fair_le
  intro w
  unfold atMost
  split <;> norm_num

private theorem exitCredit_step (P lo hi t : ℕ) (K : ℝ) (s : Pair.State)
    (hl : lo < s.1) (hh : s.1 < hi) :
    exitCredit P lo hi (t+1) K s =
      (exitCredit P lo hi t K (Pair.step s false) + exitCredit P lo hi t K (Pair.step s true)) / 2 := by
  unfold exitCredit
  rw [fair_succ, exitStep, ite_eq_left ⟨hl, hh⟩, exitStep, ite_eq_left ⟨hl, hh⟩]
  ring

/-- A tie or a loss of a path pays for an early end to the trial. Only
an uninterrupted descent may use the lower boundary hypothesis. -/
private theorem trial_compare {P m n lo hi : ℕ} (hP : 256 ≤ P) (hm : 2 ≤ m)
    {K : ℝ} (hK : 0 ≤ K)
    (hbreak : ∀ U : Family, U.card ≤ m → (U.card < m ∨ Tie U) → gap U ≤ hi →
      minMass U ≤ (P:ℝ)^20 → K ≤ fair advance n fused U)
    (hdown : ∀ U : Family, U.card = m → ¬ Tie U → gap U ≤ lo →
      minMass U ≤ (P:ℝ)^12 → K ≤ fair advance n fused U)
    (t j : ℕ) (hj : j ≤ 128) (S : Family) (hc : S.card = m) (ht : ¬ Tie S)
    (hd : lo ≠ 0 → lo+j ≤ gap S) :
    exitCredit P lo hi t K (extremes S) ≤ credit P m n t j K S := by
  induction t generalizing j S with
  | zero =>
    by_cases h : gap S ≤ lo
    · have hp := gap_pos (show 2 ≤ S.card by omega) ht
      have hj₀ : j = 0 := by specialize hd (by omega); omega
      subst j
      apply (exitCredit_le _ _ _ _ hK _).trans
      apply credit_paid hK
      rcases le_total (minMass S) ((P:ℝ)^12) with he|he
      · exact Or.inl (hdown S hc ht h he)
      exact Or.inr (reserve_down _ _ _ he)
    · simpa only [exitCredit, fair_zero, atMost, extremes_fst, ite_eq_right h, mul_zero]
        using credit_nonneg P m n 0 j hK S
  | succ t ih =>
    have hcard : 2 ≤ S.card := by omega
    by_cases h : gap S ≤ lo
    · have hp := gap_pos hcard ht
      have hj₀ : j = 0 := by specialize hd (by omega); omega
      subst j
      apply (exitCredit_le _ _ _ _ hK _).trans
      apply credit_paid hK
      rcases le_total (minMass S) ((P:ℝ)^12) with he|he
      · exact Or.inl (hdown S hc ht h he)
      exact Or.inr (reserve_down _ _ _ he)
    by_cases hh : gap S < hi
    · let f := fun x => -exitCredit P lo hi t K x
      let F := fun T => -credit P m n t (j-1) K T
      have hs := extremes_step S hcard ht f F (by
          intro b he hu
          apply neg_le_neg
          apply ih (j-1) (by omega) (advance S b) (he.trans hc) hu
          intro hl
          have := gap_le_advance S b
          specialize hd hl
          omega) (by
          intro b x hb
          apply neg_le_neg
          apply (exitCredit_le _ _ _ _ hK _).trans
          apply credit_paid hK
          rcases le_total (minMass (advance S b)) ((P:ℝ)^20) with he|he
          · exact Or.inl (hbreak _ ((card_advance_le S b).trans_eq hc) (by simpa [hc] using hb)
              ((gap_advance_le S b).trans hh) he)
          exact Or.inr (reserve_large _ _ hP (by omega) _ he))
      unfold f F at hs
      rw [exitCredit_step _ _ _ _ _ _ (by rw [extremes_fst]; exact lt_of_not_ge h)
        (by rw [extremes_fst]; exact hh)]
      linarith only [hs, credit_step P m n t j hK S hc.le]
    · have ho : ¬(lo < (extremes S).1 ∧ (extremes S).1 < hi) := by
        rw [extremes_fst]
        omega
      rw [exitCredit, fair_exit_fixed ho, atMost, extremes_fst, ite_eq_right h, mul_zero]
      exact credit_nonneg _ _ _ _ _ hK _

/-- If a drop of b in the span or a tie pays K in all well-controlled
states, one full trial pays at least K/4 without imposing any condition
on future bits. For small spans use the interval from zero to 2b. -/
theorem trial_lower {P b G n : ℕ} (hP : 256 ≤ P) (hb : 128 ≤ b)
    (hG : b ≤ G) (hcost : exitCost b G ≤ P^6) {K : ℝ} (hK : 0 ≤ K)
    (S : Family) (hc : 2 ≤ S.card) (hsize : S.card ≤ P^2)
    (ht : ¬ Tie S) (hg : gap S ≤ G) (hd : G = b ∨ G ≤ gap S)
    (hw : minMass S ≤ (P:ℝ)^12)
    (hbreak : ∀ U : Family, U.card ≤ S.card → (U.card < S.card ∨ Tie U) → gap U ≤ G+b →
      minMass U ≤ (P:ℝ)^20 → K ≤ fair advance n fused U)
    (hdown : ∀ U : Family, U.card = S.card → ¬ Tie U → gap U ≤ G-b →
      minMass U ≤ (P:ℝ)^12 → K ≤ fair advance n fused U) :
    K/4 ≤ fair advance (exitCost b G + n) fused S := by
  have h := trial_compare hP hc hK hbreak hdown (exitCost b G) 128 le_rfl S rfl ht (by omega)
  have he := fair_local_exit (show 0 < b by omega) hG (extremes S)
    (by rw [extremes_fst]; exact hg)
  have hi := reserve_initial hP hcost hsize S hw
  have hp : 0 < (P:ℝ) := by exact_mod_cast (show 0 < P by omega)
  apply le_of_mul_le_mul_left _ (pow_pos hp 12)
  unfold exitCredit credit at h
  linarith only [h, mul_le_mul_of_nonneg_left he
    (mul_nonneg (pow_pos hp 12).le hK),
    mul_le_mul_of_nonneg_left hi hK]

end Collatz.Block
