import Collatz.Budget
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Conditional gains when the sample size and window width double

Use the pairs (2m, 2m−1) for m in 1 through X.  Both conditional
tests use the same interval [m,m+D), with step-three progressions
beginning at 3m+2 and 3m−1 respectively.

`budgetMissRate_product` gives the exact survival product.
`momentGain_le_branchGain` bounds each gain from below by the ratio
of conditional moments. If the cumulative lower bounds are unbounded,
`exists_vanishing_misses_of_unbounded_gains` gives a subsequence on
which both budgeted and eventual misses have vanishing proportion.
Unboundedness itself is a hypothesis.
-/

namespace Collatz

open Finset
open scoped Classical

/-- Split a positive sample of even size into its two parity classes. -/
theorem count_double (P : ℕ → Prop) (X : ℕ) :
    count P (2 * X) = count (fun m => P (2 * m)) X + count (fun m => P (2 * m - 1)) X := by
  let s := anchors P (2 * X)
  have he : count (fun m => P (2 * m)) X = (s.filter (fun n => n % 2 = 0)).card := by
    apply card_bij (fun m _ => 2 * m)
    · intro m hm
      obtain ⟨hl, hu, hp⟩ := mem_anchors.mp hm
      exact mem_filter.mpr ⟨mem_anchors.mpr ⟨by omega, by omega, hp⟩, by omega⟩
    · intro m _ k _ h
      omega
    · intro n hn
      obtain ⟨hn, he⟩ := mem_filter.mp hn
      obtain ⟨hl, hu, hp⟩ := mem_anchors.mp hn
      have heq : 2 * (n / 2) = n := by omega
      exact ⟨n / 2, mem_anchors.mpr ⟨by omega, by omega, heq.symm ▸ hp⟩, heq⟩
  have ho : count (fun m => P (2 * m - 1)) X = (s.filter (fun n => ¬ n % 2 = 0)).card := by
    apply card_bij (fun m _ => 2 * m - 1)
    · intro m hm
      obtain ⟨hl, hu, hp⟩ := mem_anchors.mp hm
      exact mem_filter.mpr ⟨mem_anchors.mpr ⟨by omega, by omega, hp⟩, by omega⟩
    · intro m _ k _ h
      omega
    · intro n hn
      obtain ⟨hn, he⟩ := mem_filter.mp hn
      obtain ⟨hl, hu, hp⟩ := mem_anchors.mp hn
      have heq : 2 * ((n + 1) / 2) - 1 = n := by omega
      exact ⟨(n + 1) / 2, mem_anchors.mpr ⟨by omega, by omega, heq.symm ▸ hp⟩, heq⟩
  rw [he, ho, card_filter_add_card_filter_not]
  rfl

private theorem count_eq_of_pos_iff {P Q : ℕ → Prop} (X : ℕ)
    (h : ∀ m, 1 ≤ m → (P m ↔ Q m)) : count P X = count Q X :=
  Nat.le_antisymm (count_mono fun m hm _ => (h m hm).mp)
    (count_mono fun m hm _ => (h m hm).mpr)

/-- The gain at a doubling depends on two intersections with the previous misses. -/
theorem count_avoids_budget_double (k D X : ℕ) :
    count (Avoids (Budget (k + 1)) (2 * D)) (2 * X) =
      count (fun m => Avoids (Budget (k + 1)) D m ∧
        AvoidsThree (Budget k) D (3 * m + 2)) X +
      count (fun m => Avoids (Budget (k + 1)) D m ∧
        AvoidsThree (Budget k) D (3 * m - 1)) X := by
  rw [count_double]
  apply congrArg₂ (· + ·)
  · exact count_eq_of_pos_iff X (fun m _ => avoids_budget_even k D m)
  · apply count_eq_of_pos_iff
    intro m hm
    simpa only [show 2 * m - 1 = 2 * (m - 1) + 1 by omega,
      show 3 * m - 1 = 3 * (m - 1) + 2 by omega,
      Nat.sub_add_cancel hm] using avoids_budget_odd k D (m - 1)

/-- Doubling both the width and the sample size cannot increase the missed fraction. -/
theorem count_avoids_budget_double_le (k D X : ℕ) :
    count (Avoids (Budget (k + 1)) (2 * D)) (2 * X) ≤
      2 * count (Avoids (Budget (k + 1)) D) X := by
  rw [count_avoids_budget_double, two_mul]
  exact Nat.add_le_add (count_mono fun _ _ _ h => h.1) (count_mono fun _ _ _ h => h.1)

/-! ## The conditional sample at a doubling

A child anchor `n` through `2 * X` has parent `(n + 1) / 2`. The child can miss
only if that parent missed. Among these children, the number of hits in the
odd half is counted on a progression of step three. The index `k` throughout
this section is the budget *after* paying for the odd step. The budget of
the original window is always `k + 1`.
-/

/-- The two children of every missed parent, before testing the odd half. -/
noncomputable def branchSample (k D X : ℕ) : Finset ℕ :=
  anchors (fun n => Avoids (Budget (k + 1)) D ((n + 1) / 2)) (2 * X)

/-- Number of successful odd positions among the `2 * D` positions at `n`. -/
noncomputable def oddHits (k D n : ℕ) : ℕ :=
  ((range D).filter (fun i => Budget k (3 * (n / 2) + 2 + 3 * i))).card

theorem oddHits_eq_zero (k D n : ℕ) :
    oddHits k D n = 0 ↔ AvoidsThree (Budget k) D (3 * (n / 2) + 2) := by
  simp [oddHits, card_eq_zero, filter_eq_empty_iff, AvoidsThree]

theorem avoids_budget_iff_oddHits (k D n : ℕ) :
    Avoids (Budget (k + 1)) (2 * D) n ↔
      Avoids (Budget (k + 1)) D ((n + 1) / 2) ∧ oddHits k D n = 0 := by
  rw [oddHits_eq_zero]
  by_cases he : n % 2 = 0
  · have h : n = 2 * (n / 2) := by omega
    rw [show (n + 1) / 2 = n / 2 by omega]
    exact (congrArg (Avoids (Budget (k + 1)) (2 * D)) h).to_iff.trans
      (avoids_budget_even k D (n / 2))
  · have h : n = 2 * (n / 2) + 1 := by omega
    rw [show (n + 1) / 2 = n / 2 + 1 by omega]
    exact (congrArg (Avoids (Budget (k + 1)) (2 * D)) h).to_iff.trans
      (avoids_budget_odd k D (n / 2))

theorem card_branchSample (k D X : ℕ) :
    (branchSample k D X).card = 2 * count (Avoids (Budget (k + 1)) D) X := by
  change count _ (2 * X) = _
  rw [count_double, two_mul]
  apply congrArg₂ (· + ·)
  · apply count_eq_of_pos_iff
    intro m _
    rw [show (2 * m + 1) / 2 = m by omega]
  · apply count_eq_of_pos_iff
    intro m hm
    rw [show (2 * m - 1 + 1) / 2 = m by omega]

/-- The subset of the conditional sample rescued by at least one odd position. -/
noncomputable def rescued (k D X : ℕ) : Finset ℕ :=
  (branchSample k D X).filter (fun n => oddHits k D n ≠ 0)

/-- Exact conservation of the number of child anchors. -/
theorem count_avoids_add_rescued (k D X : ℕ) :
    count (Avoids (Budget (k + 1)) (2 * D)) (2 * X) + (rescued k D X).card =
      2 * count (Avoids (Budget (k + 1)) D) X := by
  have hs : anchors (Avoids (Budget (k + 1)) (2 * D)) (2 * X) =
      (branchSample k D X).filter (fun n => oddHits k D n = 0) := by
    ext n
    rw [mem_filter, branchSample, mem_anchors, mem_anchors]
    rw [avoids_budget_iff_oddHits]
    simp only [and_assoc]
  unfold count rescued
  rw [hs, card_filter_add_card_filter_not, card_branchSample]
  rfl

/-- The conditional probability of an odd hit. When no parents miss, this
gain is zero and its survival factor is one. -/
noncomputable def branchGain (k D X : ℕ) : ℝ :=
  (rescued k D X).card / ((branchSample k D X).card : ℝ)

/-- Uniform average over children of missed parents, zero on an empty sample. -/
noncomputable def branchMean (k D X : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ n ∈ branchSample k D X, f n) / ((branchSample k D X).card : ℝ)

theorem branchGain_nonneg (k D X : ℕ) : 0 ≤ branchGain k D X := by
  unfold branchGain
  positivity

theorem branchGain_le_one (k D X : ℕ) : branchGain k D X ≤ 1 := by
  have hc : (rescued k D X).card ≤ (branchSample k D X).card :=
    card_le_card (filter_subset _ _)
  unfold branchGain
  by_cases h : (branchSample k D X).card = 0
  · simp [h]
  · apply (div_le_iff₀ (by positivity : 0 < ((branchSample k D X).card : ℝ))).mpr
    rw [one_mul]
    exact_mod_cast hc

/-- Conditional Cauchy-Schwarz for any score supported on the rescued children. -/
theorem branchMean_sq_le (k D X : ℕ) (f : ℕ → ℝ)
    (hf : ∀ n ∈ branchSample k D X, oddHits k D n = 0 → f n = 0) :
    branchMean k D X f ^ 2 ≤
      branchGain k D X * branchMean k D X (fun n => f n ^ 2) := by
  have hsum (g : ℕ → ℝ) (hg : ∀ n ∈ branchSample k D X, oddHits k D n = 0 → g n = 0) :
      ∑ n ∈ branchSample k D X, g n = ∑ n ∈ rescued k D X, g n := by
    symm
    apply sum_subset (filter_subset _ _)
    intro n hn hne
    exact hg n hn (by_contra fun h => hne (mem_filter.mpr ⟨hn, h⟩))
  unfold branchMean branchGain
  rw [hsum f hf, hsum (fun n => f n ^ 2) (fun n hn h => by simp [hf n hn h]),
      div_pow, div_mul_div_comm, ← sq]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  simpa using sum_mul_sq_le_sq_mul_sq (rescued k D X) (fun _ => (1 : ℝ)) f

/-- A lower bound for the actual gain using the first two conditional moments.
If the second moment vanishes the quotient is interpreted as zero. -/
noncomputable def momentGain (k D X : ℕ) : ℝ :=
  branchMean k D X (fun n => oddHits k D n) ^ 2 /
    branchMean k D X (fun n => (oddHits k D n : ℝ) ^ 2)

theorem momentGain_le_branchGain (k D X : ℕ) :
    momentGain k D X ≤ branchGain k D X := by
  unfold momentGain
  have hnonneg : 0 ≤ branchMean k D X (fun n => (oddHits k D n : ℝ) ^ 2) := by
    unfold branchMean
    positivity
  rcases hnonneg.eq_or_lt with he | hp
  · rw [← he, div_zero]
    exact branchGain_nonneg _ _ _
  · apply (div_le_iff₀ hp).mpr
    exact branchMean_sq_le k D X (fun n => oddHits k D n) (fun _ _ h => by simp [h])

/-! ## Exact products and decay along a family of finite experiments -/

/-- Fraction of missed windows at odd budget `k + 1`, set to zero when `X = 0`. -/
noncomputable def budgetMissRate (k D X : ℕ) : ℝ :=
  (count (Avoids (Budget (k + 1)) D) X : ℝ) / X

theorem budgetMissRate_nonneg (k D X : ℕ) : 0 ≤ budgetMissRate k D X := by
  unfold budgetMissRate
  positivity

theorem budgetMissRate_le_one (k D X : ℕ) : budgetMissRate k D X ≤ 1 := by
  unfold budgetMissRate
  rcases X with _ | X
  · simp
  · apply (div_le_iff₀ (by positivity : (0 : ℝ) < ↑(X + 1 : ℕ))).mpr
    rw [one_mul]
    exact_mod_cast count_le _ _

theorem budgetMissRate_double (k D X : ℕ) :
    budgetMissRate k (2 * D) (2 * X) = budgetMissRate k D X * (1 - branchGain k D X) := by
  have hc := count_avoids_add_rescued k D X
  rw [← card_branchSample] at hc
  have hm : (count (Avoids (Budget (k + 1)) (2 * D)) (2 * X) : ℝ) =
      (branchSample k D X).card * (1 - branchGain k D X) := by
    by_cases h : (branchSample k D X).card = 0
    · have hz : count (Avoids (Budget (k + 1)) (2 * D)) (2 * X) = 0 := by omega
      simp [hz, h]
    · have h' : ((branchSample k D X).card : ℝ) ≠ 0 := by exact_mod_cast h
      rw [branchGain, mul_sub, mul_one, mul_div_cancel₀ _ h']
      exact eq_sub_of_add_eq (by exact_mod_cast hc)
  unfold budgetMissRate
  rw [hm, card_branchSample, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
      mul_assoc, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0), div_mul_eq_mul_div]

/-- Exact survival product. Only the sample size and window width double.
All factors use the same budget and include children from both parity classes. -/
theorem budgetMissRate_product (k D X t : ℕ) :
    budgetMissRate k (2 ^ t * D) (2 ^ t * X) =
      budgetMissRate k D X *
        ∏ j ∈ range t, (1 - branchGain k (2 ^ j * D) (2 ^ j * X)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', mul_assoc, mul_assoc, budgetMissRate_double, ih,
        prod_range_succ, mul_assoc]

/-- Lower estimates may be inserted at each step, including the moment bound.
No independence of the successive branch tests is assumed. -/
theorem budgetMissRate_le_exp (k D X t : ℕ) (a : ℕ → ℝ)
    (ha : ∀ j < t, a j ≤ branchGain k (2 ^ j * D) (2 ^ j * X)) :
    budgetMissRate k (2 ^ t * D) (2 ^ t * X) ≤ Real.exp (-(∑ j ∈ range t, a j)) := by
  rw [budgetMissRate_product, ← sum_neg_distrib, Real.exp_sum]
  calc
    _ ≤ 1 * ∏ j ∈ range t, Real.exp (-a j) := by
      refine mul_le_mul (budgetMissRate_le_one _ _ _) ?_
        (prod_nonneg fun _ _ => sub_nonneg.mpr (branchGain_le_one _ _ _)) zero_le_one
      apply prod_le_prod₀ (fun _ _ => sub_nonneg.mpr (branchGain_le_one _ _ _))
      intro j hj
      have h := ha j (mem_range.mp hj)
      linarith only [h, Real.add_one_le_exp (-a j)]
    _ = _ := one_mul _

open Filter
open scoped Topology

/-- A triangular array is allowed. Within each row the budget stays fixed
through all doublings, but it may change from one row to the next. -/
theorem budgetMissRate_tendsto_zero (k D X t : ℕ → ℕ) (a : ℕ → ℕ → ℝ)
    (ha : ∀ i j, j < t i → a i j ≤ branchGain (k i) (2 ^ j * D i) (2 ^ j * X i))
    (hs : Tendsto (fun i => ∑ j ∈ range (t i), a i j) atTop atTop) :
    Tendsto (fun i => budgetMissRate (k i) (2 ^ (t i) * D i) (2 ^ (t i) * X i))
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hs))
    (fun _ => budgetMissRate_nonneg _ _ _) ?_
  exact fun i => budgetMissRate_le_exp _ _ _ _ (a i) (ha i)

/-- The ratio of conditional moments alone supplies a sufficient criterion. -/
theorem budgetMissRate_tendsto_zero_of_moments (k D X t : ℕ → ℕ)
    (hs : Tendsto (fun i => ∑ j ∈ range (t i),
      momentGain (k i) (2 ^ j * D i) (2 ^ j * X i)) atTop atTop) :
    Tendsto (fun i => budgetMissRate (k i) (2 ^ (t i) * D i) (2 ^ (t i) * X i))
      atTop (𝓝 0) :=
  budgetMissRate_tendsto_zero k D X t _ (fun _ _ _ => momentGain_le_branchGain _ _ _) hs

/-- Mere unboundedness of the cumulative lower bounds supplies a subsequence.
This also controls the proportion of windows with no eventual visit, because
every budgeted hit is an actual visit to 1. -/
theorem exists_vanishing_misses_of_unbounded_gains (k D X t : ℕ → ℕ) (a : ℕ → ℕ → ℝ)
    (ha : ∀ i j, j < t i → a i j ≤ branchGain (k i) (2 ^ j * D i) (2 ^ j * X i))
    (hu : ∀ R : ℝ, ∃ i, R ≤ ∑ j ∈ range (t i), a i j) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => budgetMissRate (k (φ n)) (2 ^ (t (φ n)) * D (φ n))
        (2 ^ (t (φ n)) * X (φ n))) atTop (𝓝 0) ∧
      Tendsto (fun n => (count (Misses (2 ^ (t (φ n)) * D (φ n)))
        (2 ^ (t (φ n)) * X (φ n)) : ℝ) / ↑(2 ^ (t (φ n)) * X (φ n))) atTop (𝓝 0) := by
  let S (i : ℕ) := ∑ j ∈ range (t i), a i j
  have hf (n : ℕ) : ∃ᶠ i in atTop, (n : ℝ) ≤ S i := by
    rw [frequently_atTop]
    intro N
    let M := (range N).sup t
    obtain ⟨i, hi⟩ := hu ((n : ℝ) + M + 1)
    change (n : ℝ) + M + 1 ≤ S i at hi
    have hb : S i ≤ t i := by
      calc
        S i ≤ ∑ _ ∈ range (t i), (1 : ℝ) :=
          sum_le_sum fun j hj => (ha i j (mem_range.mp hj)).trans (branchGain_le_one _ _ _)
        _ = _ := by simp
    refine ⟨i, ?_, by linarith [Nat.cast_nonneg (α := ℝ) M]⟩
    by_contra! h
    have hm : t i ≤ M := le_sup (f := t) (mem_range.mpr h)
    have hm' : (t i : ℝ) ≤ M := by exact_mod_cast hm
    linarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨φ, hφ, hlim⟩ := extraction_forall_of_frequently hf
  have hs : Tendsto (fun n => S (φ n)) atTop atTop :=
    tendsto_atTop_mono hlim tendsto_natCast_atTop_atTop
  have h := budgetMissRate_tendsto_zero (k ∘ φ) (D ∘ φ) (X ∘ φ) (t ∘ φ) (a ∘ φ)
    (fun n => ha (φ n)) hs
  refine ⟨φ, hφ, h, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => by positivity) ?_
  intro n
  unfold budgetMissRate
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  exact count_mono fun _ _ _ hm => (misses_iff_forall_budget _ _).mp hm _

/-! ## Boundary checks -/

-- Extinction gives a factor of one for every further doubling.
example (k D X : ℕ) (h : count (Avoids (Budget (k + 1)) D) X = 0) :
    1 - branchGain k D X = 1 := by
  simp [branchGain, card_branchSample, h]

-- Empty windows have no successful odd positions and hence zero gain.
example (k X : ℕ) : branchGain k 0 X = 0 := by
  simp [branchGain, rescued, oddHits]

-- At budget one, the parent 3 misses. Its odd child 5 is rescued by 8,
-- while its even child 6 has no odd hit since 7 maps to 11.
example : oddHits 0 1 5 = 1 ∧ oddHits 0 1 6 = 0 := by
  have h8 : Budget 0 8 := by
    have h := budget_one 0
    exact (budget_even 0 4).mpr ((budget_even 0 2).mpr ((budget_even 0 1).mpr h))
  have h11 : ¬ Budget 0 11 := fun h =>
    (by decide : (5 : ℕ) ≠ 0) ((budget_zero_odd 5).mp h)
  simp [oddHits, filter_singleton, h8, h11]

end Collatz
