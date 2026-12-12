import Collatz.PairHolding
import Collatz.PairMoments
import Collatz.PairTrials

/-!
# A bounded-cost correction for visits to the zero-gap level

The geometric curvature pays the weighted moment's error at positive gaps.
At zero gap, large offsets are paid for by contraction of the moment.
A finite trial potential covers the remaining nonzero offsets.
-/

namespace Collatz.Pair

private noncomputable def visitG (k : ℕ) : ℝ := 100000 * (1 - (19 / 20) ^ k)

private noncomputable def visitR (k : ℕ) : ℝ := (9 / 10) ^ (k - 1)

private theorem visitG_nonneg (k : ℕ) : 0 ≤ visitG k :=
  mul_nonneg (by norm_num) (sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num)))

private theorem visitG_le (k : ℕ) : visitG k ≤ 100000 := by
  unfold visitG
  linarith only [show 0 ≤ (19 / 20 : ℝ) ^ k by positivity]

private theorem visitR_nonneg (k : ℕ) : 0 ≤ visitR k := by
  unfold visitR
  positivity

/-- Bernoulli's inequality for the ratio 19/18, written without division
by the geometric weight. -/
private theorem visit_weights (k : ℕ) :
    (3 * (k : ℝ) + 54) * (9 / 10) ^ k ≤ 54 * (19 / 20 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Nat.cast_succ, pow_succ, pow_succ]
    have h := mul_nonneg (Nat.cast_nonneg (α := ℝ) k)
      (show 0 ≤ (9 / 10 : ℝ) ^ k by positivity)
    linarith only [ih, h]

private theorem visit_curvature (k : ℕ) (hk : 0 < k) (u : ℝ) (hu : u ≤ 3 * k) :
    (visitG (k + 1) + visitG (k - 1)) / 2 + visitR k * (u + 2) ≤ visitG k := by
  cases k with
  | zero => omega
  | succ k =>
    rw [Nat.cast_succ] at hu
    have hr : 0 ≤ (9 / 10 : ℝ) ^ k := by positivity
    have ht : 0 ≤ (19 / 20 : ℝ) ^ k := by positivity
    simp only [visitG, visitR, Nat.add_sub_cancel, pow_succ]
    linarith only [visit_weights k, hr, ht, mul_le_mul_of_nonneg_left hu hr]

private theorem visit_large_moment (c : ℤ) (hc : 10000200 ^ 2 < c.natAbs) :
    10000200 ≤ moment (0, c) := by
  have hm : (10000200 : ℝ) ^ 2 ≤ (c.natAbs : ℝ) := by exact_mod_cast hc.le
  have he : (c.natAbs : ℝ) = |(c : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  rw [he] at hm
  simp only [moment, z, pow_zero, div_one]
  exact (Real.le_sqrt (by norm_num) (abs_nonneg _)).mpr hm

private theorem visit_zero_step (c : ℤ) :
    (W (step (0, c) false) + W (step (0, c) true)) / 2 ≤
      (99 / 100) * W (0, c) + 1 := by
  have hw : W (0, c) = moment (0, c) := by simp [W]
  rw [hw]
  linarith only [W_le_moment (step (0, c) false),
    W_le_moment (step (0, c) true), moment_step (0, c)]

private theorem visit_combine (S : State → ℝ) (hs : ∀ s, 0 ≤ S s)
    (hu : ∀ s, S s ≤ 100000)
    (hd : ∀ s, 0 < s.1 →
      (S (step s false) + S (step s true)) / 2 + visitR s.1 ≤ S s) :
    ∃ (C : ℝ) (V : State → ℝ), 0 ≤ C ∧ (∀ s, 0 ≤ V s) ∧
      (∀ s, V s ≤ C + moment s) ∧
      (∀ s, s ≠ (0, 0) → (V (step s false) + V (step s true)) / 2 +
        (if s.1 = 0 then 1 else 0) ≤ V s) := by
  obtain ⟨C, P, hC, hp, hpu, hpd, hpt⟩ := exists_trial_potential (10000200 ^ 2)
  refine ⟨100000 + 100002 * C, fun s => W s + S s + 100002 * P s, ?_, ?_, ?_, ?_⟩
  · positivity
  · intro s
    exact add_nonneg (add_nonneg (W_nonneg s) (hs s)) (mul_nonneg (by norm_num) (hp s))
  · intro s
    linarith only [W_le_moment s, hu s, hpu s]
  · intro s hne
    by_cases hk : s.1 = 0
    · obtain ⟨k, c⟩ := s
      change k = 0 at hk
      subst k
      have hc : c ≠ 0 := by
        intro h
        exact hne (by rw [h])
      simp only [ite_true]
      by_cases hb : c.natAbs ≤ 10000200 ^ 2
      · linarith only [visit_zero_step c, W_nonneg (0, c), hs (0, c),
          hu (step (0, c) false), hu (step (0, c) true), hpt c hc hb]
      · have hw : 10000200 ≤ W (0, c) := by
          simpa only [W, pow_zero, one_mul] using visit_large_moment c (lt_of_not_ge hb)
        linarith only [visit_zero_step c, hw, hs (0, c),
          hu (step (0, c) false), hu (step (0, c) true), hpd (0, c)]
    · simp only [hk, ite_false]
      have hsettle := hd s (Nat.pos_of_ne_zero hk)
      unfold visitR at hsettle
      linarith only [W_step s, W_nonneg s, hsettle, hpd s]

/-- The potential dominates one visit on each nonabsorbed step at
zero gap. At every other nonabsorbed state its conditional mean does
not increase. -/
theorem exists_visit_potential :
    ∃ (C : ℝ) (V : State → ℝ), 0 ≤ C ∧ (∀ s, 0 ≤ V s) ∧
      (∀ s, V s ≤ C + moment s) ∧
      (∀ s, s ≠ (0, 0) → (V (step s false) + V (step s true)) / 2 +
        (if s.1 = 0 then 1 else 0) ≤ V s) := by
  apply visit_combine (settle visitG visitR) (settle_nonneg _ _)
  · intro s
    exact (settle_le visitG_nonneg visitR_nonneg s).trans (visitG_le s.1)
  · intro s hk
    exact settle_step visitG_nonneg visitR_nonneg s hk
      (visit_curvature s.1 hk _ (v_real_le s.1 hk))

end Collatz.Pair
