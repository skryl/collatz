import Collatz.Coverage

/-!
# From the dyadic lower bound to polynomial coverage

Use the next dyadic window to dominate a requested integer width.
The dyadic cost loses only a constant factor in the exponent.  For
power widths this gives a contradiction to any saving strictly
larger than the resulting quadratic exponent, even on a subsequence.
-/

namespace Collatz

/-- The input counts positive anchors and uses integer division in the loss. -/
def DyadicMissLower : Prop :=
  ∃ Q C : ℕ, 0 < Q ∧ 0 < C ∧ (¬ Conjecture →
    ∃ d X₀ : ℕ, 0 < d ∧ ∀ X ≥ X₀, ∀ w : ℕ, Q * w ≤ X.log2 →
      X ≤ d * 2 ^ (C * (1 + w ^ 2 / X.log2)) * count (Misses (2 ^ w)) X)

/-- Absolute constants control the width range and the quadratic loss.
The prefactor and onset may depend on the counterexample. -/
def QuadraticMissLower : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ (¬ Conjecture →
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ D : ℕ,
      1 ≤ D → (D : ℝ) ≤ (X : ℝ) ^ c →
      ρ * Real.exp (-C * (Real.log D) ^ 2 / Real.log X) ≤
        (count (Misses D) X : ℝ) / X)

/-- Arbitrarily large samples with a polynomially small missed fraction. -/
def PowerWindowBound (p q : ℝ) : Prop :=
  ∀ N : ℕ, ∃ X ≥ N,
    (count (Misses ⌊(X : ℝ) ^ p⌋₊) X : ℝ) / X ≤ (X : ℝ) ^ (-q)

private theorem dyadic_width {D : ℕ} (hD : 1 ≤ D) :
    ∃ w : ℕ, D ≤ 2 ^ w ∧ w * Real.log 2 ≤ 2 * Real.log D := by
  by_cases h : D = 1
  · exact ⟨0, by simp [h], by simp [h]⟩
  have hd : D ≠ 0 := by omega
  refine ⟨D.log2 + 1, ((Nat.log2_lt hd).mp (Nat.lt_succ_self _)).le, ?_⟩
  have hl : (D.log2 : ℝ) * Real.log 2 ≤ Real.log D := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.log2_self_le hd)
  have hr : Real.log 2 ≤ Real.log D :=
    Real.log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ D by omega))
  push_cast
  linarith only [hl, hr]

private theorem log_sample {X : ℕ} (hX : 2 ≤ X) :
    Real.log X ≤ 2 * X.log2 * Real.log 2 := by
  have hx : X ≠ 0 := by omega
  have hl : (1 : ℝ) ≤ X.log2 := by
    exact_mod_cast (Nat.le_log2 hx).mpr (show 2 ^ 1 ≤ X by simpa)
  have hu : (X : ℝ) ≤ 2 ^ (X.log2 + 1) := by
    exact_mod_cast ((Nat.log2_lt hx).mp (Nat.lt_succ_self _)).le
  apply (Real.log_le_log (by positivity) hu).trans
  rw [Real.log_pow, Nat.cast_add, Nat.cast_one]
  exact mul_le_mul_of_nonneg_right (by linarith only [hl])
    (Real.log_nonneg (by norm_num))

private theorem dyadic_allowed {X Q w D : ℕ} (hQ : 0 < Q) (hX : 2 ≤ X)
    (hD : 1 ≤ D) (hw : w * Real.log 2 ≤ 2 * Real.log D)
    (hsize : (D : ℝ) ≤ (X : ℝ) ^ (1 / (4 * (Q : ℝ)))) : Q * w ≤ X.log2 := by
  have hlog := Real.log_le_log (by positivity) hsize
  rw [Real.log_rpow (by positivity), div_mul_eq_mul_div, one_mul] at hlog
  have hm := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * Q)).mp hlog
  have h : ((Q * w : ℕ) : ℝ) * Real.log 2 ≤ X.log2 * Real.log 2 := by
    rw [Nat.cast_mul]
    linarith only [mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α := ℝ) Q), hm,
      log_sample hX]
  exact_mod_cast (mul_le_mul_iff_left₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mp h

private theorem dyadic_cost {X w D : ℕ} (hX : 2 ≤ X)
    (hw : w * Real.log 2 ≤ 2 * Real.log D) :
    ((w ^ 2 / X.log2 : ℕ) : ℝ) * Real.log 2 ≤
      8 * (Real.log D) ^ 2 / Real.log X := by
  have hx : (1 : ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : (X.log2 : ℝ) * ((w ^ 2 / X.log2 : ℕ) : ℝ) ≤ (w : ℝ) ^ 2 := by
    exact_mod_cast Nat.mul_div_le (w ^ 2) X.log2
  apply (le_div_iff₀ (Real.log_pos hx)).mpr
  calc
    _ ≤ ((w ^ 2 / X.log2 : ℕ) : ℝ) * Real.log 2 * (2 * X.log2 * Real.log 2) :=
      mul_le_mul_of_nonneg_left (log_sample hX) (by positivity)
    _ ≤ 2 * (w * Real.log 2) ^ 2 := by
      linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg (Real.log 2))]
    _ ≤ 8 * (Real.log D) ^ 2 := by
      linarith only [pow_le_pow_left₀ (by positivity) hw 2]

private theorem dyadic_penalty {X w D : ℕ} (hX : 2 ≤ X)
    (hw : w * Real.log 2 ≤ 2 * Real.log D) (C : ℕ) :
    (2 : ℝ) ^ (C * (1 + w ^ 2 / X.log2)) ≤
      2 ^ C * Real.exp (8 * (C : ℝ) * (Real.log D) ^ 2 / Real.log X) := by
  have he (a : ℕ) : (2 : ℝ) ^ a = Real.exp (a * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  rw [he, he C, ← Real.exp_add, Real.exp_le_exp]
  push_cast
  have hb := mul_le_mul_of_nonneg_left (dyadic_cost hX hw) (Nat.cast_nonneg (α := ℝ) C)
  rw [← mul_div_assoc] at hb
  rw [show 8 * (C : ℝ) * (Real.log D) ^ 2 = C * (8 * (Real.log D) ^ 2) by ring]
  linarith only [hb]

/-- The dyadic constants Q, C give real constants 1/(4Q), 8C. -/
theorem quadratic_miss_lower (hNat : DyadicMissLower) : QuadraticMissLower := by
  obtain ⟨Q, C, hQ, hC, hf⟩ := hNat
  refine ⟨1 / (4 * (Q : ℝ)), 8 * (C : ℝ), by positivity, by positivity, ?_⟩
  intro h
  obtain ⟨d, N, hd, ht⟩ := hf h
  refine ⟨1 / ((d : ℝ) * 2 ^ C), by positivity, max N 2, ?_⟩
  intro X hX D hD hsize
  have hX' : 2 ≤ X := (le_max_right N 2).trans hX
  obtain ⟨w, hw, hlog⟩ := dyadic_width hD
  have hQw := dyadic_allowed hQ hX' hD hlog hsize
  have hcount : count (Misses (2 ^ w)) X ≤ count (Misses D) X :=
    count_mono (fun _ _ _ => misses_mono hw)
  have hib := (ht X ((le_max_left N 2).trans hX) w hQw).trans
    (Nat.mul_le_mul_left _ hcount)
  have hib' : (X : ℝ) ≤ (d : ℝ) * 2 ^ (C * (1 + w ^ 2 / X.log2)) * count (Misses D) X :=
    by exact_mod_cast hib
  let B : ℝ := 8 * (C : ℝ) * (Real.log D) ^ 2 / Real.log X
  have hpen : (X : ℝ) ≤
      (d * 2 ^ C * Real.exp B) * (count (Misses D) X : ℝ) := by
    apply hib'.trans
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    rw [mul_assoc (d : ℝ)]
    exact mul_le_mul_of_nonneg_left (dyadic_penalty hX' hlog C) (Nat.cast_nonneg _)
  have hx : 0 < X := by omega
  rw [neg_mul, neg_div, Real.exp_neg]
  change 1 / ((d : ℝ) * 2 ^ C) * (Real.exp B)⁻¹ ≤ _
  rw [← div_eq_mul_inv, div_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [one_mul, mul_comm]
  exact hpen

private theorem power_width_pos {p : ℝ} (hp : 0 < p) {X : ℕ} (hX : 1 ≤ X) :
    1 ≤ ⌊(X : ℝ) ^ p⌋₊ := by
  apply Nat.le_floor
  rw [Nat.cast_one]
  exact Real.one_le_rpow (by exact_mod_cast hX) hp.le

private theorem power_penalty {C p : ℝ} (hC : 0 < C) (hp : 0 < p) {X : ℕ} (hX : 2 ≤ X) :
    (X : ℝ) ^ (-(C * p ^ 2)) ≤
      Real.exp (-C * (Real.log ⌊(X : ℝ) ^ p⌋₊) ^ 2 / Real.log X) := by
  have hx : (1 : ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hx' : (0 : ℝ) < X := zero_lt_one.trans hx
  have hd : (1 : ℝ) ≤ ⌊(X : ℝ) ^ p⌋₊ :=
    by exact_mod_cast power_width_pos hp (show 1 ≤ X by omega)
  have hr := Real.log_le_log (zero_lt_one.trans_le hd)
    (Nat.floor_le (by positivity : (0 : ℝ) ≤ (X : ℝ) ^ p))
  rw [Real.log_rpow hx'] at hr
  rw [Real.rpow_def_of_pos hx', Real.exp_le_exp]
  apply (le_div_iff₀ (Real.log_pos hx)).mpr
  linarith only [mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.log_nonneg hd) hr 2) hC.le]

private theorem power_separation {ρ q s : ℝ} (hρ : 0 < ρ) (hs : s < q)
    {X : ℕ} (hx : Real.exp (-Real.log ρ / (q - s)) < X) :
    (X : ℝ) ^ (-q) < ρ * (X : ℝ) ^ (-s) := by
  have hX : (0 : ℝ) < X := (Real.exp_pos _).trans hx
  have hl := Real.log_lt_log (Real.exp_pos _) hx
  rw [Real.log_exp, div_lt_iff₀ (sub_pos.mpr hs)] at hl
  rw [Real.rpow_def_of_pos hX, Real.rpow_def_of_pos hX, ← Real.exp_log hρ,
    ← Real.exp_add, Real.exp_lt_exp]
  linarith only [hl]

private theorem power_bound_of_conjecture (h : Conjecture)
    {p : ℝ} (hp : 0 < p) (q : ℝ) : PowerWindowBound p q := by
  intro N
  refine ⟨N + 1, by omega, ?_⟩
  have he : anchors (Misses ⌊((N + 1 : ℕ) : ℝ) ^ p⌋₊) (N + 1) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro n hn
    obtain ⟨hpos, _, hm⟩ := mem_anchors.mp hn
    exact hm 0 (power_width_pos hp (by omega)) (h n hpos)
  rw [count, he, Finset.card_empty, Nat.cast_zero, zero_div]
  positivity

/-- Any exponent above the quadratic threshold suffices, on any
unbounded set of sample sizes. Both constants precede the exponents. -/
theorem power_coverage_exponents_iff (hNat : DyadicMissLower) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ p q : ℝ, 0 < p → p ≤ c → C * p ^ 2 < q →
      (PowerWindowBound p q ↔ Conjecture) := by
  obtain ⟨c, C, hc, hC, hlow⟩ := quadratic_miss_lower hNat
  refine ⟨c, C, hc, hC, ?_⟩
  intro p q hp hpc hq
  refine ⟨?_, fun h => power_bound_of_conjecture h hp q⟩
  intro hs
  by_contra hfail
  obtain ⟨ρ, hρ, X₀, hl⟩ := hlow hfail
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp (-Real.log ρ / (q - C * p ^ 2)))
  obtain ⟨X, hX, hb⟩ := hs (max 2 (max X₀ N))
  have hX₂ : 2 ≤ X := by omega
  have hX₁ : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hD := power_width_pos hp (show 1 ≤ X by omega)
  have hD' : (⌊(X : ℝ) ^ p⌋₊ : ℝ) ≤ (X : ℝ) ^ c :=
    (Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow_of_exponent_le hX₁ hpc)
  have hsep := power_separation hρ hq
    (hN.trans_le (Nat.cast_le.mpr (show N ≤ X by omega)))
  exact hsep.not_ge ((mul_le_mul_of_nonneg_left
    (power_penalty hC hp hX₂) hρ.le).trans ((hl X (by omega) _ hD hD').trans hb))

/-- At all sufficiently small fixed power widths, a saving of one
hundredth of the width exponent is equivalent to universal convergence. -/
theorem power_coverage_iff (hNat : DyadicMissLower) :
    ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ p : ℝ, 0 < p → p ≤ p₀ →
      (PowerWindowBound p (p / 100) ↔ Conjecture) := by
  obtain ⟨c, C, hc, hC, h⟩ := power_coverage_exponents_iff hNat
  refine ⟨min c (1 / (200 * C)), by positivity, ?_⟩
  intro p hp hpc
  obtain ⟨hl, hr⟩ := le_min_iff.mp hpc
  apply h _ _ hp hl
  have hs := (le_div_iff₀ (by positivity : (0 : ℝ) < 200 * C)).mp hr
  linarith only [mul_le_mul_of_nonneg_right hs hp.le, hp]

end Collatz
