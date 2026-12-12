import Collatz.BlockDrop
import Collatz.BlockWeight

/-!
# Merging a bounded family at the diffusive scale

Over a stage of n bits the expected size decreases by a positive
amount, while the expected weight remains bounded by a multiple of
the original scale. To iterate, extend the next stage's success bound
to an affine lower bound valid on all families, then average it.
-/

namespace Collatz.Block

/-- Once there is at most one point, every continuation stays fused. -/
theorem fair_fused_eq_one (n : ℕ) (S : Family) (h : S.card ≤ 1) :
    fair advance n fused S = 1 := by
  induction n generalizing S with
  | zero => simp [fused, h]
  | succ n ih =>
    rw [fair_succ, ih _ ((card_advance_le S false).trans h),
      ih _ ((card_advance_le S true).trans h)]
    norm_num

private theorem affine_lower {W : Family → ℝ} (hw : ∀ T, 0 ≤ W T)
    {p L : ℝ} (hp : 0 ≤ p) (hL : 0 < L) {M r : ℕ}
    (h : ∀ T : Family, T.card ≤ M → W T ≤ L → p ≤ fair advance r fused T)
    (T : Family) :
    p * (1 - (1 / ((M : ℝ) + 1) * size T + 1 / L * W T)) ≤ fair advance r fused T := by
  have hs : 0 ≤ 1 / ((M : ℝ) + 1) * size T := by unfold size; positivity
  have hg : 0 ≤ 1 / L * W T := mul_nonneg (by positivity) (hw _)
  have hn : 0 ≤ fair advance r fused T := by
    apply fair_nonneg
    intro U
    unfold fused
    split <;> norm_num
  by_cases hc : T.card ≤ M
  · by_cases hT : W T ≤ L
    · exact (mul_le_of_le_one_right hp (sub_le_self _ (add_nonneg hs hg))).trans (h T hc hT)
    · have h₁ : 1 ≤ 1 / L * W T := by
        rw [one_div, le_inv_mul_iff₀ hL, mul_one]
        exact le_of_not_ge hT
      exact (mul_nonpos_of_nonneg_of_nonpos hp (by linarith only [h₁, hs])).trans hn
  · have h₁ : 1 ≤ 1 / ((M : ℝ) + 1) * size T := by
      rw [one_div, le_inv_mul_iff₀ (by positivity), mul_one]
      unfold size
      exact_mod_cast (show M + 1 ≤ T.card by omega)
    exact (mul_nonpos_of_nonneg_of_nonpos hp (by linarith only [h₁, hg])).trans hn

/-- Average a success estimate on a bounded region through any first
stage. Only the expected weight and expected size are needed. -/
theorem fair_fused_affine {W : Family → ℝ} (hw : ∀ T, 0 ≤ W T)
    {p L : ℝ} (hp : 0 ≤ p) (hL : 0 < L) {M r : ℕ}
    (h : ∀ T : Family, T.card ≤ M → W T ≤ L → p ≤ fair advance r fused T)
    (n : ℕ) (S : Family) :
    p * (1 - (1 / ((M : ℝ) + 1) * fair advance n size S + 1 / L * fair advance n W S))
      ≤ fair advance (n + r) fused S := by
  have hav := fair_mono advance n (affine_lower hw hp hL h) S
  rw [fair_mul_left, fair_sub_fun, fair_const, fair_add_fun, fair_mul_left, fair_mul_left] at hav
  rw [fair_add]
  exact hav

private theorem bounded_merger_aux (M K : ℕ) :
    ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ S : Family,
      S.card ≤ M → weight S ≤ (K : ℝ) * Real.sqrt n → p ≤ fair advance (M * n) fused S := by
  obtain ⟨C, hC, hw'⟩ := fair_weight_le
  induction M generalizing K with
  | zero =>
    refine ⟨1, zero_lt_one, le_rfl, 0, ?_⟩
    intro n _ S h _
    exact (fair_fused_eq_one _ S (by omega)).ge
  | succ M ih =>
    obtain ⟨q, hq, hq₁, n₁, hdrop⟩ := size_drop (K + 1)
    let A := (M : ℝ) + 1
    let d := q / (2 * A)
    have hA : 0 < A := by unfold A; positivity
    have hd₀ : 0 < d := by unfold d; positivity
    have hd₁ : d ≤ 1 := by
      apply (div_le_iff₀ (by positivity : 0 < 2 * A)).mpr
      unfold A
      linarith [Nat.cast_nonneg (α := ℝ) M]
    obtain ⟨J, hJ⟩ := exists_nat_gt (C * (1 + A + K) / d)
    have hJ₀ : (0 : ℝ) < J := lt_trans (by positivity) hJ
    obtain ⟨p, hp, hp₁, n₂, hnext⟩ := ih J
    refine ⟨p * d, mul_pos hp hd₀, (mul_le_of_le_one_right hp.le hd₁).trans hp₁,
      n₁ + n₂ + 1, ?_⟩
    intro n hn S hcard hwt
    have hsmall : p * d ≤ 1 := (mul_le_of_le_one_right hp.le hd₁).trans hp₁
    by_cases hs : S.card ≤ 1
    · exact hsmall.trans_eq (fair_fused_eq_one _ S hs).symm
    have hn₁ : 1 ≤ Real.sqrt n :=
      Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ n by omega))
    have hL : 0 < (J : ℝ) * Real.sqrt n := mul_pos hJ₀ (zero_lt_one.trans_le hn₁)
    have hS : size S ≤ A := by unfold size A; exact_mod_cast hcard
    -- The approximate minimizing center costs one extra unit of scale.
    obtain ⟨z, hz⟩ := weight_approx S
    have hsize := hdrop n (by omega) S (by omega) z (by
      rw [Nat.cast_add, Nat.cast_one]
      linarith only [hz, hwt, hn₁])
    have hsize' : 1 / A * fair advance n size S ≤ 1 - 2 * d := by
      rw [one_div, inv_mul_le_iff₀ hA]
      have he : d * (2 * A) = q := div_mul_cancel₀ _ (by positivity)
      linarith only [hsize, hS, he]
    have hweight : 1 / ((J : ℝ) * Real.sqrt n) * fair advance n weight S ≤ d := by
      rw [one_div, inv_mul_le_iff₀ hL]
      calc
        _ ≤ C * (1 + size S + weight S) := hw' n S
        _ ≤ C * ((1 + A + K) * Real.sqrt n) := by
          apply mul_le_mul_of_nonneg_left _ hC.le
          have h₁ := le_mul_of_one_le_right (show 0 ≤ 1 + A by positivity) hn₁
          linarith only [h₁, hS, hwt]
        _ ≤ _ := by
          have h₂ := (div_lt_iff₀ hd₀).mp hJ
          linarith only [mul_le_mul_of_nonneg_right h₂.le (Real.sqrt_nonneg n)]
    rw [Nat.succ_mul, Nat.add_comm (M * n)]
    apply le_trans _ (fair_fused_affine weight_nonneg hp.le hL (hnext n (by omega)) n S)
    apply mul_le_mul_of_nonneg_left _ hp.le
    unfold A at hsize'
    linarith only [hsize', hweight]

/-- A fixed number of points with count spread and mass of order √n
merges in a fixed multiple of n steps with positive probability. -/
theorem bounded_merger (M K : ℕ) :
    ∃ p : ℝ, 0 < p ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ S : Family,
      S.card ≤ M → weight S ≤ (K : ℝ) * Real.sqrt n → p ≤ fair advance (M * n) fused S := by
  obtain ⟨p, hp, _, h⟩ := bounded_merger_aux M K
  exact ⟨p, hp, h⟩

/-- Adding further suffix bits cannot separate a fused family. -/
theorem fair_fused_mono {m n : ℕ} (h : m ≤ n) (S : Family) :
    fair advance m fused S ≤ fair advance n fused S := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [fair_add]
  apply fair_mono
  intro T
  by_cases ht : T.card ≤ 1
  · rw [fair_fused_eq_one r T ht, fused, ite_eq_left ht]
  · rw [fused, ite_eq_right ht]
    apply fair_nonneg
    intro U
    unfold fused
    split <;> norm_num

private theorem stage_sqrt_le {M n : ℕ} (hM : 0 < M) (hn : 1 ≤ n / M) :
    Real.sqrt n ≤ Real.sqrt (2 * (M : ℝ)) * Real.sqrt (↑(n / M) : ℝ) := by
  have hb : M ≤ M * (n / M) := Nat.le_mul_of_pos_right M hn
  have h : n ≤ 2 * M * (n / M) := by
    rw [mul_assoc]
    have := Nat.div_add_mod n M
    have := Nat.mod_lt n hM
    omega
  rw [← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt (by exact_mod_cast h)

/-- If a first stage leaves bounded expected size and expected weight
of order √n, then n additional bits suffice for a uniformly positive
chance of fusion. The starting family and first stage are arbitrary. -/
theorem averaged_merger (B K : ℝ) :
    ∃ p : ℝ, 0 < p ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ t (S : Family),
      fair advance t size S ≤ B → fair advance t weight S ≤ K * Real.sqrt n →
        p ≤ fair advance (t + n) fused S := by
  obtain ⟨M, hM⟩ := exists_nat_gt (4 * |B|)
  have hM₀ : (0 : ℝ) < M := lt_of_le_of_lt (by positivity) hM
  have hM' : 0 < M := by exact_mod_cast hM₀
  obtain ⟨J, hJ⟩ := exists_nat_gt (4 * |K| * Real.sqrt (2 * (M : ℝ)))
  have hJ₀ : (0 : ℝ) < J := lt_of_le_of_lt (by positivity) hJ
  obtain ⟨p, hp, n₀, hmerge⟩ := bounded_merger M J
  refine ⟨p / 2, by positivity, (n₀ + 1) * M, ?_⟩
  intro n hn t S hs hw
  have hn' := (Nat.le_div_iff_mul_le hM').mpr hn
  have hn₁ : 1 ≤ n / M := by omega
  have hL : 0 < (J : ℝ) * Real.sqrt (↑(n / M) : ℝ) := by positivity
  have hs' : 1 / ((M : ℝ) + 1) * fair advance t size S ≤ 1 / 4 := by
    rw [one_div, inv_mul_le_iff₀ (by positivity)]
    linarith only [hs, le_abs_self B, hM]
  have hw' : 1 / ((J : ℝ) * Real.sqrt (↑(n / M) : ℝ)) * fair advance t weight S ≤ 1 / 4 := by
    rw [one_div, inv_mul_le_iff₀ hL]
    apply hw.trans
    apply (mul_le_mul (le_abs_self K) (stage_sqrt_le hM' hn₁)
      (Real.sqrt_nonneg _) (abs_nonneg _)).trans
    linarith only [mul_le_mul_of_nonneg_right hJ.le (Real.sqrt_nonneg (↑(n / M) : ℝ))]
  have ht : t + M * (n / M) ≤ t + n := Nat.add_le_add_left (Nat.mul_div_le n M) t
  apply le_trans _ (fair_fused_mono ht S)
  apply le_trans _ (fair_fused_affine weight_nonneg hp.le hL (hmerge _ (by omega)) t S)
  rw [div_eq_mul_one_div]
  apply mul_le_mul_of_nonneg_left _ hp.le
  linarith only [hs', hw']

end Collatz.Block
