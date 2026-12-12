import Collatz.Reduction

/-!
# Fitting the critical width into a binary prefix

Reserve a quarter of the prefix for each of two long segments. A block
cap of the form `2^(m²)` then suffices for the critical width with `m²`
at most a fixed multiple of the square root of one segment length.
The compression cost `F m²` fits in the remaining prefix for large samples.
-/

namespace Collatz

private theorem square_cover (x : ℝ) (hx : 1 ≤ x) :
    ∃ m : ℕ, 0 < m ∧ x ≤ ((m ^ 2 : ℕ) : ℝ) ∧ ((m ^ 2 : ℕ) : ℝ) ≤ 4 * x := by
  have hs := Real.one_le_sqrt.mpr hx
  have hs' : 0 ≤ Real.sqrt x := Real.sqrt_nonneg _
  refine ⟨⌈Real.sqrt x⌉₊, Nat.ceil_pos.mpr (by linarith), ?_, ?_⟩
  · rw [Nat.cast_pow]
    exact (Real.sqrt_le_iff.mp (Nat.le_ceil _)).2
  · have hu : (⌈Real.sqrt x⌉₊ : ℝ) ≤ 2 * Real.sqrt x :=
      (Nat.ceil_lt_add_one hs').le.trans (by linarith)
    rw [Nat.cast_pow]
    apply (pow_le_pow_left₀ (Nat.cast_nonneg _) hu 2).trans
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    norm_num

private theorem prefix_log_bound {q X n : ℕ} (hq : 0 < q) (hX : 0 < X) (hn : 0 < n)
    (hp : prefixLength q X < (n + 1) * 4) :
    Real.log X ≤ (8 * (q : ℝ) * Real.log 2) * n := by
  have hd : X.log2 < 8 * q * n := calc
    X.log2 < (n + 1) * 4 * q := Nat.lt_mul_of_div_lt hp hq
    _ ≤ (2 * n) * 4 * q := Nat.mul_le_mul_right q (Nat.mul_le_mul_right _ (by omega))
    _ = 8 * q * n := by ring
  have hb : (X : ℝ) < 2 ^ (8 * q * n) := by
    exact_mod_cast (Nat.log2_lt hX.ne').mp hd
  apply (Real.log_le_log (by positivity) hb.le).trans
  rw [Real.log_pow]
  push_cast
  exact le_of_eq (by ring)

/-- The multiplier `K` is fixed before the lower bound on the segment
length is chosen. Only the threshold for `X` depends on that lower bound. -/
theorem critical_schedule (A : ℝ) (hA : 0 < A) (q : ℕ) (hq : 2 ≤ q) (F : ℕ) :
    ∃ K : ℕ, ∀ n₀ : ℕ, ∃ X₀ : ℕ, ∀ X ≥ X₀, ∃ m n : ℕ,
      0 < m ∧ 0 < n ∧ n₀ ≤ n ∧ criticalWidth A X ≤ 2 ^ (m ^ 2) ∧
      ((m ^ 2 : ℕ) : ℝ) ≤ K * Real.sqrt n ∧ F * m ^ 2 + 2 * n ≤ prefixLength q X := by
  let c := 8 * (q : ℝ) * Real.log 2
  let a := max 1 (A * Real.sqrt c / Real.log 2)
  let K := ⌈4 * a⌉₊
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq' : 0 < q := by omega
  have hc : 0 ≤ c := by unfold c; positivity
  have ha : 1 ≤ a := le_max_left _ _
  have hscale : A * Real.sqrt c ≤ a * Real.log 2 :=
    (div_le_iff₀ hl).mp (le_max_right _ _)
  refine ⟨K, ?_⟩
  intro n₀
  let N := max 1 (max n₀ ((F * K) ^ 2))
  refine ⟨2 ^ (N * 4 * q), ?_⟩
  intro X hX
  let n := prefixLength q X / 4
  have hX' : 0 < X := lt_of_lt_of_le (Nat.two_pow_pos _) hX
  have hN : N ≤ n := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
    apply (Nat.le_div_iff_mul_le hq').mpr
    exact (Nat.le_log2 hX'.ne').mpr hX
  obtain ⟨hn, hn₀, hcost⟩ := (show 1 ≤ n ∧ n₀ ≤ n ∧ (F * K) ^ 2 ≤ n from
    by simpa only [N, max_le_iff] using hN)
  have hs : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  obtain ⟨m, hm, hcover, hcap⟩ := square_cover (a * Real.sqrt n)
    (one_le_mul_of_one_le_of_one_le ha hs)
  have hm' : ((m ^ 2 : ℕ) : ℝ) ≤ K * Real.sqrt n := by
    rw [← mul_assoc] at hcap
    exact hcap.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Real.sqrt_nonneg _))
  refine ⟨m, n, hm, hn, hn₀, ?_, hm', ?_⟩
  · have hp : prefixLength q X < (n + 1) * 4 :=
      Nat.lt_mul_of_div_lt (Nat.lt_succ_self n) (by decide : 0 < 4)
    have hlog : Real.log X ≤ c * n := prefix_log_bound hq' hX' hn hp
    apply Nat.floor_le_of_le
    calc
      Real.exp (A * Real.sqrt (Real.log X))
        ≤ Real.exp (A * Real.sqrt (c * n)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlog) hA.le)
      _ = Real.exp (A * Real.sqrt c * Real.sqrt n) := by rw [Real.sqrt_mul hc, mul_assoc]
      _ ≤ Real.exp ((m ^ 2 : ℕ) * Real.log 2) := by
        apply Real.exp_le_exp.mpr
        apply (mul_le_mul_of_nonneg_right hscale (Real.sqrt_nonneg _)).trans
        rw [mul_right_comm]
        exact mul_le_mul_of_nonneg_right hcover hl.le
      _ = ((2 ^ (m ^ 2) : ℕ) : ℝ) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        push_cast
        rfl
  · have hf : (F : ℝ) * K ≤ Real.sqrt n := by
      apply (Real.le_sqrt (by positivity) (by positivity)).mpr
      exact_mod_cast hcost
    have hfit : (F : ℝ) * ((m ^ 2 : ℕ) : ℝ) ≤ n := by
      apply (mul_le_mul_of_nonneg_left hm' (Nat.cast_nonneg F)).trans
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_right hf (Real.sqrt_nonneg _)).trans
        (Real.mul_self_sqrt (Nat.cast_nonneg n)).le
    have hfit' : F * m ^ 2 ≤ n := by exact_mod_cast hfit
    have hroom : n * 4 ≤ prefixLength q X := Nat.div_mul_le_self _ _
    omega

end Collatz
