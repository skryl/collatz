import Collatz.Trace
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat

/-!
# Capping the inverse exponents in a finite trace test

At each depth retain the inverse exponents from 1 through K with their
original weights. A forward edge below M needs at most log₂(3 M + 1)
bits. Four further bits suffice for a second predecessor that is a unit,
so the finite sum still has the two contributions required by the test.
-/

namespace Collatz.Trace

open Finset

/-- The contribution is zero when the inverse step is not integral. -/
noncomputable def contribution (f : ℕ → ℝ) (m b : ℕ) : ℝ :=
  if 2 ^ b * m % 3 = 1 then
    3 / (2 : ℝ) ^ b * f ((2 ^ b * m - 1) / 3)
  else 0

/-- Finite inverse mass with exponents capped at K, without renormalization. -/
noncomputable def W (K : ℕ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | t + 1, m => ∑ b ∈ Icc 1 K, contribution (W K t) m b

private theorem contribution_of_edge (f : ℕ → ℝ) {x m a : ℕ}
    (h : 3 * x + 1 = 2 ^ a * m) :
    contribution f m a = 3 / (2 : ℝ) ^ a * f x := by
  rw [contribution, ← h, ite_eq_left (by omega), show (3 * x + 1 - 1) / 3 = x by omega]

theorem contribution_nonneg {f : ℕ → ℝ} (h : ∀ x, 0 ≤ f x) (m b : ℕ) :
    0 ≤ contribution f m b := by
  unfold contribution
  split
  · exact mul_nonneg (by positivity) (h _)
  · exact le_rfl

private theorem small_exponent {m : ℕ} (hm : Valid m) :
    ∃ a x : ℕ, 1 ≤ a ∧ a ≤ 4 ∧ 3 * x + 1 = 2 ^ a * m ∧ Valid x := by
  unfold Valid at hm
  obtain ⟨a, x, ha, ha', he, hx⟩ :
      ∃ a x : ℕ, 1 ≤ a ∧ a ≤ 2 ∧ 3 * x + 1 = 2 ^ a * m ∧ x % 2 = 1 := by
    by_cases h : m % 3 = 1
    · refine ⟨2, (4 * m - 1) / 3, by decide, by decide, ?_, ?_⟩ <;> norm_num <;> omega
    · refine ⟨1, (2 * m - 1) / 3, by decide, by decide, ?_, ?_⟩ <;> norm_num <;> omega
  by_cases hv : x % 3 = 0
  · refine ⟨a + 2, 4 * x + 1, by omega, by omega, ?_, by unfold Valid; omega⟩
    rw [pow_add, mul_comm (2 ^ a), mul_assoc, ← he]
    omega
  · exact ⟨a, x, ha, by omega, he, by unfold Valid; omega⟩

open scoped Classical in
private noncomputable def testPoints (M : ℕ) : Finset (ℕ × ℕ) :=
  range (M + 1) ×ˢ ((range (16 * M + 6)).filter Valid)

private theorem mem_testPoints {M t x : ℕ} :
    (t, x) ∈ testPoints M ↔ t ≤ M ∧ x ≤ 16 * M + 5 ∧ Valid x := by
  simp only [testPoints, mem_product, mem_range, mem_filter, Nat.lt_succ_iff]

private theorem testPoints_nonempty (M : ℕ) : (testPoints M).Nonempty :=
  ⟨(0, 1), mem_testPoints.mpr ⟨by omega, by omega, by unfold Valid; decide⟩⟩

/-- The minimum over all depth and target pairs used by a finite test. -/
noncomputable def finiteFloor (M : ℕ) (F : ℕ → ℕ → ℝ) : ℝ :=
  (testPoints M).inf' (testPoints_nonempty M) (fun p => F p.1 p.2)

theorem finiteFloor_le {M : ℕ} (F : ℕ → ℕ → ℝ) {t x : ℕ}
    (ht : t ≤ M) (hx : x ≤ 16 * M + 5) (hv : Valid x) :
    finiteFloor M F ≤ F t x :=
  inf'_le (fun p : ℕ × ℕ => F p.1 p.2) (mem_testPoints.mpr ⟨ht, hx, hv⟩)

/-- An upper bound for the exponents need only reach four past the
largest possible edge exponent. One of the next two children is a unit. -/
private theorem sibling {M x y a : ℕ} (hx : x ≤ M) (he : 3 * x + 1 = 2 ^ a * y) :
    ∃ b z : ℕ, a < b ∧ b ≤ a + 4 ∧ z ≤ 16 * M + 5 ∧ Valid z ∧ 3 * z + 1 = 2 ^ b * y := by
  by_cases hv : (4 * x + 1) % 3 = 0
  · refine ⟨a + 4, 16 * x + 5, by omega, le_rfl, by omega, by unfold Valid; omega, ?_⟩
    rw [pow_add, mul_comm (2 ^ a), mul_assoc, ← he]
    omega
  · refine ⟨a + 2, 4 * x + 1, by omega, by omega, by omega, by unfold Valid; omega, ?_⟩
    rw [pow_add, mul_comm (2 ^ a), mul_assoc, ← he]
    omega

section Dominates

variable {K : ℕ} {F : ℕ → ℕ → ℝ} (hf : ∀ m, F 0 m = 1)
  (hstep : ∀ t m, (∑ b ∈ Icc 1 K, contribution (F t) m b) ≤ F (t + 1) m)

include hf hstep

theorem dominates_nonneg (t m : ℕ) : 0 ≤ F t m := by
  induction t generalizing m with
  | zero => rw [hf]; exact zero_le_one
  | succ t ih =>
    exact (sum_nonneg fun b _ => contribution_nonneg ih m b).trans (hstep t m)

theorem dominates_pos (hK : 4 ≤ K) (t : ℕ) {m : ℕ} (hm : Valid m) :
    0 < F t m := by
  induction t generalizing m with
  | zero => rw [hf]; exact zero_lt_one
  | succ t ih =>
    obtain ⟨a, x, ha, ha', he, hx⟩ := small_exponent hm
    have hn := dominates_nonneg hf hstep t
    apply lt_of_lt_of_le _ (hstep t m)
    apply lt_of_lt_of_le _ (single_le_sum
      (fun b _ => contribution_nonneg hn m b) (mem_Icc.mpr ⟨ha, ha'.trans hK⟩))
    rw [contribution_of_edge _ he]
    exact mul_pos (by positivity) (ih hx)

theorem finiteFloor_pos (M : ℕ) (hK : 4 ≤ K) : 0 < finiteFloor M F := by
  apply (lt_inf'_iff _).mpr
  rintro ⟨t, x⟩ h
  exact dominates_pos hf hstep hK t (mem_testPoints.mp h).2.2

private theorem edge_lower {M x y t : ℕ} (h : (3 * M + 1).log2 + 4 ≤ K)
    (ht : t < M) (hx : x ≤ M) (hy : Valid y) (he : Edge x y) :
    (y : ℝ) * (3 * F t x + (3 / 16) * finiteFloor M F) ≤
      (3 * (x : ℝ) + 1) * F (t + 1) y := by
  obtain ⟨a, ha, hedge⟩ := he
  obtain ⟨b, z, hab, hb, hz, hvalid, hE⟩ := sibling hx hedge
  have hlog : a ≤ (3 * M + 1).log2 := by
    apply (Nat.le_log2 (by omega)).mpr
    calc
      2 ^ a ≤ 2 ^ a * y := Nat.le_mul_of_pos_right _ hy.1
      _ = 3 * x + 1 := hedge.symm
      _ ≤ 3 * M + 1 := by omega
  have hsub : ({a, b} : Finset ℕ) ⊆ Icc 1 K := by
    intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rw [mem_Icc]
    omega
  have hsum := (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ =>
    contribution_nonneg (dominates_nonneg hf hstep t) y i)).trans (hstep t y)
  rw [sum_pair hab.ne, contribution_of_edge _ hedge, contribution_of_edge _ hE] at hsum
  have hc := finiteFloor_pos hf hstep M (show 4 ≤ K by omega)
  have hterm : 3 / (2 : ℝ) ^ (a + 4) * finiteFloor M F ≤ 3 / (2 : ℝ) ^ b * F t z :=
    mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_right₀ (by norm_num) hb)) (finiteFloor_le F ht.le hz hvalid) hc.le (by positivity)
  have hpair := (add_le_add le_rfl hterm).trans hsum
  have hReal : 3 * (x : ℝ) + 1 = (2 : ℝ) ^ a * (y : ℝ) := by exact_mod_cast hedge
  rw [hReal]
  apply le_trans _ (mul_le_mul_of_nonneg_left hpair (by positivity))
  rw [pow_add, mul_comm ((2 : ℝ) ^ a) y, mul_assoc, mul_add ((2 : ℝ) ^ a),
    ← mul_assoc ((2 : ℝ) ^ a), mul_div_cancel₀ _ (by positivity),
    ← mul_assoc ((2 : ℝ) ^ a), mul_comm ((2 : ℝ) ^ a) ((2 : ℝ) ^ 4),
    ← div_div, mul_div_cancel₀ _ (by positivity)]
  norm_num

end Dominates

/-- The finite test applies to any inverse mass dominating the capped sum
at every step, including a periodic summation of the whole tail. -/
noncomputable def testOfDominates (M K : ℕ) (h : (3 * M + 1).log2 + 4 ≤ K)
    (F : ℕ → ℕ → ℝ) (hf : ∀ m, F 0 m = 1)
    (hstep : ∀ t m, (∑ b ∈ Icc 1 K, contribution (F t) m b) ≤ F (t + 1) m) :
    Test M where
  W := F
  c := finiteFloor M F
  pos := finiteFloor_pos hf hstep M (by omega)
  floor := fun _ ht _ hx hv => finiteFloor_le F ht hx hv
  flow := fun _ ht _ hx _ _ _ hy he => edge_lower hf hstep h ht hx hy he

@[simp] theorem W_zero (K m : ℕ) : W K 0 m = 1 := by rw [W]

theorem W_succ (K t m : ℕ) :
    W K (t + 1) m = ∑ b ∈ Icc 1 K, contribution (W K t) m b := by rw [W]

private theorem W_step_le (K t m : ℕ) :
    (∑ b ∈ Icc 1 K, contribution (W K t) m b) ≤ W K (t + 1) m :=
  (W_succ K t m).ge

theorem W_nonneg (K t m : ℕ) : 0 ≤ W K t m :=
  dominates_nonneg (W_zero K) (W_step_le K) t m

theorem W_pos {K m : ℕ} (hK : 4 ≤ K) (t : ℕ) (hm : Valid m) : 0 < W K t m :=
  dominates_pos (W_zero K) (W_step_le K) hK t hm

/-- Minimum of the capped inverse masses in the test region. -/
noncomputable def cappedFloor (M K : ℕ) : ℝ := finiteFloor M (W K)

theorem cappedFloor_pos (M : ℕ) {K : ℕ} (hK : 4 ≤ K) : 0 < cappedFloor M K :=
  finiteFloor_pos (W_zero K) (W_step_le K) M hK

/-- The capped recurrence supplies a test up to M at every adequate cap. -/
noncomputable def cappedTest (M K : ℕ) (h : (3 * M + 1).log2 + 4 ≤ K) : Test M :=
  testOfDominates M K h (W K) (W_zero K) (W_step_le K)

/-- A single comparison of the capped masses suffices for a passing test. -/
theorem pass_of_capped (M K : ℕ) (h : (3 * M + 1).log2 + 4 ≤ K)
    (hpass : W K M M ^ 2 ≤ (M : ℝ) * cappedFloor M K ^ 2) : Pass M :=
  ⟨cappedTest M K h, hpass⟩

end Collatz.Trace
