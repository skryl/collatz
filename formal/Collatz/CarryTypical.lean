import Collatz.CarryUniform

/-!
# Typical minimum inverse costs over unit residues

Each cost of length `n` depends only on the class modulo `3^(n+1)`.
There are `2 * 3^n` unit classes. A binomial estimate gives an explicit
exponential upper bound on the fraction with cost per label below any
fixed slope between one and the entropy root. The upper deviation uses
the uniform endpoint theorem and is eventually empty.
-/

namespace Collatz.Carry

open Finset Filter
open scoped Classical Topology

/-- Changing the initial root by a multiple of the ternary period
preserves the existence of a legal word within the same budget. -/
theorem Within.congr {n s x y : ℕ} (h : Within n s x)
    (hxy : x ≡ y [MOD 3 ^ (n+1)]) : Within n s y :=
  table_transfer hxy.symm h

theorem minCost_congr {n x y : ℕ} (hxy : x ≡ y [MOD 3 ^ (n+1)]) :
    minCost n x = minCost n y := by
  have h3 : x % 3 = y % 3 := hxy.of_dvd (dvd_pow_self _ (by omega))
  by_cases hx : x % 3 ≠ 0
  · have hy : y % 3 ≠ 0 := by rwa [← h3]
    exact le_antisymm
      (minCost_le_of_within ((within_minCost n y hy).congr hxy.symm))
      (minCost_le_of_within ((within_minCost n x hx).congr hxy))
  · have hy : ¬ y % 3 ≠ 0 := by rwa [← h3]
    simp only [minCost, dite_eq_right hx, dite_eq_right hy]

theorem minCost_mod (n x : ℕ) :
    minCost n (x % 3 ^ (n+1)) = minCost n x :=
  minCost_congr (Nat.mod_modEq _ _)

/-- Canonical representatives of the unit cylinders of length `n+1`. -/
def unitResidues (n : ℕ) : Finset ℕ :=
  (range (3 ^ (n+1))).filter fun x => x % 3 ≠ 0

theorem unitResidues_card (n : ℕ) : (unitResidues n).card = 2 * 3^n := by
  rw [← card_range 2, ← card_range (3^n), ← card_product]
  symm
  refine card_bij (fun p _ => 3 * p.2 + p.1 + 1) ?_ ?_ ?_
  · intro p hp
    simp only [mem_product, mem_range] at hp
    simp only [unitResidues, mem_filter, mem_range, pow_succ]
    omega
  · intro p hp q hq h
    simp only [mem_product, mem_range] at hp hq
    apply Prod.ext <;> omega
  · intro x hx
    simp only [unitResidues, mem_filter, mem_range, pow_succ] at hx
    exact ⟨(x % 3 - 1, x / 3), by simp only [mem_product, mem_range]; omega, by omega⟩

/-- The slope of the entropy curve at `c > 1`. -/
noncomputable def entropySlope (c : ℝ) : ℝ :=
  Real.log c - Real.log (c-1)

theorem entropySlope_pos {c : ℝ} (hc : 1 < c) : 0 < entropySlope c :=
  sub_pos.mpr (Real.log_lt_log (sub_pos.mpr hc) (by linarith))

/-- Binomial count using the tangent to entropy at any tilt `c > 1`. -/
theorem choose_le_tangent {s n : ℕ} {c : ℝ} (hc : 1 < c) :
    (s.choose n : ℝ) ≤ Real.exp (n * entropy c + (s - c*n) * entropySlope c) := by
  by_cases hn : n ≤ s
  · have h₁ := sub_pos.mpr hc
    have h₀ := zero_lt_one.trans hc
    have hp : (0:ℝ) < s.choose n := by exact_mod_cast Nat.choose_pos hn
    have hterm : (c-1) ^ (s-n) * (s.choose n : ℝ) ≤ c ^ s := by
      have h := single_le_sum (s := range (s+1))
        (f := fun j => (1:ℝ)^j * (c-1)^(s-j) * (s.choose j : ℝ))
        (fun _ _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le hn))
      rw [← add_pow, one_pow, one_mul, add_sub_cancel] at h
      exact h
    have hb := Real.log_le_log (by positivity) hterm
    rw [Real.log_mul (by positivity) hp.ne', Real.log_pow, Real.log_pow, Nat.cast_sub hn] at hb
    rw [← Real.log_le_log_iff hp (by positivity), Real.log_exp, entropy, entropySlope]
    linarith only [hb]
  · rw [Nat.choose_eq_zero_of_lt (by omega : s < n), Nat.cast_zero]
    positivity

/-- The unpruned count at a real slope. This holds at every length,
including zero, without a Stirling approximation. -/
theorem choose_le_entropy {s n : ℕ} {c : ℝ} (hc : 1 < c) (hs : (s : ℝ) ≤ c * n) :
    (s.choose n : ℝ) ≤ Real.exp (entropy c) ^ n := by
  rw [← Real.exp_nat_mul]
  refine (choose_le_tangent hc).trans (Real.exp_le_exp.mpr ?_)
  exact add_le_of_nonpos_right
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) (entropySlope_pos hc).le)

/-- Fraction among unit residues, for a subset of `unitResidues n`. -/
noncomputable def unitFraction (n : ℕ) (S : Finset ℕ) : ℝ :=
  S.card / ((unitResidues n).card : ℝ)

theorem unitFraction_nonneg (n : ℕ) (S : Finset ℕ) : 0 ≤ unitFraction n S :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Unit residues with minimum total cost at most a real budget. -/
noncomputable def lowCost (n : ℕ) (b : ℝ) : Finset ℕ :=
  (unitResidues n).filter fun x => (minCost n x : ℝ) ≤ b

theorem lowCost_card_le (n : ℕ) (b : ℝ) :
    (lowCost n b).card ≤ 2 * (⌊b⌋₊).choose n := by
  have hs : lowCost n b ⊆ roots n ⌊b⌋₊ := by
    intro x hx
    obtain ⟨hx, hcost⟩ := mem_filter.mp hx
    obtain ⟨hlt, hunit⟩ := mem_filter.mp hx
    have hmem := ((within_minCost n x hunit).mono (Nat.le_floor hcost)).mem_roots
    rwa [Nat.mod_eq_of_lt (mem_range.mp hlt)] at hmem
  exact (card_le_card hs).trans (roots_card_le _ _)

/-- Exponential lower tail for the total cost, including budgets within
a sublinear distance of the entropy threshold. -/
theorem lowCost_fraction {κ : ℝ} (hκ : 1 < κ) (he : entropy κ = Real.log 3)
    (n : ℕ) (b : ℝ) :
    unitFraction n (lowCost n b) ≤ Real.exp ((b - κ*n) * entropySlope κ) := by
  by_cases hb : 0 ≤ b
  · have hchoose := choose_le_tangent (s := ⌊b⌋₊) (n := n) hκ
    rw [he, Real.exp_add, Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ) < 3)] at hchoose
    have hh : ((⌊b⌋₊).choose n : ℝ) ≤ 3^n * Real.exp ((b - κ*n) * entropySlope κ) := by
      refine hchoose.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
      exact mul_le_mul_of_nonneg_right (sub_le_sub_right (Nat.floor_le hb) _)
        (entropySlope_pos hκ).le
    rw [unitFraction, unitResidues_card, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow,
      Nat.cast_ofNat, div_le_iff₀ (by positivity)]
    have ht : ((lowCost n b).card : ℝ) ≤ 2 * ((⌊b⌋₊).choose n : ℝ) :=
      by exact_mod_cast lowCost_card_le n b
    linarith only [ht, hh]
  · have h : lowCost n b = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx =>
      hb ((Nat.cast_nonneg _).trans (mem_filter.mp hx).2)
    rw [unitFraction, h, card_empty, Nat.cast_zero, zero_div]
    exact (Real.exp_pos _).le

/-- Unit residues admitting a legal word with average cost at most `c`.
At length zero the average is zero by convention. -/
noncomputable def cheaper (n : ℕ) (c : ℝ) : Finset ℕ :=
  (unitResidues n).filter fun x => (minCost n x : ℝ) / n ≤ c

theorem cheaper_card_le (n : ℕ) {c : ℝ} (hc : 1 < c) :
    ((cheaper n c).card : ℝ) ≤ 2 * Real.exp (entropy c) ^ n := by
  have hc' := zero_lt_one.trans hc
  have hs : cheaper n c ⊆ lowCost n (c * n) := by
    intro x hx
    obtain ⟨hx, h⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨hx, ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h₀ := minCost_le_four 0 x
      simp [show minCost 0 x = 0 by omega]
    · exact (div_le_iff₀ (by positivity : (0:ℝ) < n)).mp h
  have hn := (card_le_card hs).trans (lowCost_card_le n (c * n))
  calc
    ((cheaper n c).card : ℝ) ≤ 2 * ((⌊c*n⌋₊).choose n : ℝ) := by exact_mod_cast hn
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (choose_le_entropy hc (Nat.floor_le (by positivity))) (by norm_num)

/-- Explicit exponential bound, with a base less than one precisely
for slopes in the interval from one to the entropy root. -/
theorem cheaper_fraction (n : ℕ) {c : ℝ} (hc : 1 < c) :
    unitFraction n (cheaper n c) ≤ Real.exp (entropy c - Real.log 3) ^ n := by
  rw [unitFraction, unitResidues_card, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow,
    Nat.cast_ofNat, Real.exp_sub, Real.exp_log (by norm_num : (0:ℝ) < 3), div_pow]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right (cheaper_card_le n hc)
    (by positivity : (0:ℝ) ≤ 3^n)]

/-- Residues where the optimal average differs from `κ` by at least `ε`. -/
noncomputable def atypical (n : ℕ) (κ ε : ℝ) : Finset ℕ :=
  (unitResidues n).filter fun x => ε ≤ |(minCost n x : ℝ) / n - κ|

/-- The upper deviation is eventually absent, uniformly in the root.
Only the lower deviation needs a counting estimate. -/
theorem atypical_exp {κ ε : ℝ} (hκ : 1 < κ) (he : entropy κ = Real.log 3) (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
      ∀ᶠ n : ℕ in atTop, unitFraction n (atypical n κ ε) ≤ ρ ^ n := by
  let c := (max 1 (κ-ε) + κ) / 2
  have hc : 1 < c := by dsimp [c]; linarith [le_max_left (1:ℝ) (κ-ε)]
  have hc' : κ-ε ≤ c := by dsimp [c]; linarith [le_max_right (1:ℝ) (κ-ε)]
  have hlt : c < κ := by
    have h : max 1 (κ-ε) < κ := max_lt hκ (by linarith)
    dsimp [c]
    linarith
  refine ⟨Real.exp (entropy c - Real.log 3), Real.exp_pos _, ?_, ?_⟩
  · exact Real.exp_lt_one_iff.mpr (sub_neg.mpr ((entropy_strictMono hc hκ hlt).trans_eq he))
  · filter_upwards [(worst_limit hκ he).eventually
      (gt_mem_nhds (by linarith : κ < κ + ε))] with n hn
    have hs : atypical n κ ε ⊆ cheaper n c := by
      intro x hx
      obtain ⟨hm, hx⟩ := mem_filter.mp hx
      refine mem_filter.mpr ⟨hm, ?_⟩
      have hu := (mem_filter.mp hm).2
      have hw : (minCost n x : ℝ) / n ≤ (worst n : ℝ) / n :=
        div_le_div_of_nonneg_right (by exact_mod_cast minCost_le_of_within (covers_worst n x hu))
          (Nat.cast_nonneg _)
      change (worst n : ℝ) / n < κ + ε at hn
      rcases le_abs.mp hx with h | h <;> linarith
    exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card hs))
      (Nat.cast_nonneg _)).trans (cheaper_fraction n hc)

/-- Convergence in probability over the finite uniform units. -/
theorem typical_limit {κ ε : ℝ} (hκ : 1 < κ) (he : entropy κ = Real.log 3) (hε : 0 < ε) :
    Tendsto (fun n => unitFraction n (atypical n κ ε)) atTop (𝓝 0) := by
  obtain ⟨ρ, hp, hlt, h⟩ := atypical_exp hκ he hε
  exact squeeze_zero' (Eventually.of_forall fun _ => unitFraction_nonneg _ _) h
    (tendsto_pow_atTop_nhds_zero_of_lt_one hp.le hlt)

end Collatz.Carry
