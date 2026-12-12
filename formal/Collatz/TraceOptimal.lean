import Collatz.Trace
import Mathlib.Data.Finset.Lattice.Fold

/-!
# The optimal finite test for the local inverse inequalities

At depth zero use the floor ratio 1/y. At each later depth take the
maximum of this floor and the values required by the predecessors of y.
The resulting test attains the least possible ratio at every eligible
depth and target simultaneously.
-/

namespace Collatz.Trace

open Finset

private local instance validDecidable (x : ℕ) : Decidable (Valid x) := by
  unfold Valid
  infer_instance

/-- Zero stands for the floor option. Every other entry is an odd
predecessor in the finite range, with its exponent explicitly bounded. -/
def options (M y : ℕ) : Finset ℕ :=
  insert 0 ((range (M + 1)).filter (fun x =>
    Valid x ∧ ∃ a ≤ (3 * M + 1).log2, 0 < a ∧ 3 * x + 1 = 2 ^ a * y))

theorem zero_mem_options (M y : ℕ) : 0 ∈ options M y := mem_insert_self _ _

theorem mem_options {M x y : ℕ} (vy : Valid y) :
    x ∈ options M y ↔ x = 0 ∨ (x ≤ M ∧ Valid x ∧ Edge x y) := by
  simp only [options, mem_insert, mem_filter, mem_range, Nat.lt_succ_iff]
  apply or_congr_right
  constructor
  · rintro ⟨hx, vx, a, _, ha, he⟩
    exact ⟨hx, vx, a, ha, he⟩
  · rintro ⟨hx, vx, a, ha, he⟩
    refine ⟨hx, vx, a, (Nat.le_log2 (by omega : 3 * M + 1 ≠ 0)).mpr ?_, ha, he⟩
    apply (Nat.le_mul_of_pos_right _ vy.1).trans
    omega

/-- Required ratio at y from one option x and the previous ratios r. -/
noncomputable def optionRatio (y : ℕ) (r : ℕ → ℝ) (x : ℕ) : ℝ :=
  if x = 0 then 1 / (y : ℝ)
  else (3 * x * r x + 3 / 16) / (3 * x + 1)

/-- A finite recurrence with only rational values. -/
noncomputable def optimalRatio (M : ℕ) : ℕ → ℕ → ℝ
  | 0, y => 1 / (y : ℝ)
  | t+1, y => (options M y).sup' ⟨0, zero_mem_options M y⟩
      (optionRatio y (optimalRatio M t))

private theorem optimal_floor (M t y : ℕ) : 1 / (y : ℝ) ≤ optimalRatio M t y := by
  cases t with
  | zero => exact le_rfl
  | succ t =>
    rw [optimalRatio]
    have h := le_sup' (optionRatio y (optimalRatio M t)) (zero_mem_options M y)
    rw [optionRatio, ite_eq_left rfl] at h
    exact h

private theorem optimal_edge {M x y : ℕ} (t : ℕ) (hx : x ≤ M)
    (vx : Valid x) (vy : Valid y) (he : Edge x y) :
    3 * x * optimalRatio M t x + 3 / 16 ≤ optimalRatio M (t+1) y * (3 * x + 1) := by
  have hm := (mem_options (M := M) vy).mpr (Or.inr ⟨hx, vx, he⟩)
  have h := le_sup' (optionRatio y (optimalRatio M t)) hm
  rw [optionRatio, ite_eq_right vx.1.ne'] at h
  rw [optimalRatio]
  exact (div_le_iff₀ (by positivity)).mp h

/-- The recurrence, rescaled from ratios to a test with unit floor. -/
noncomputable def optimalTest (M : ℕ) : Test M where
  W t y := if y ≤ M then y * optimalRatio M t y else 1
  c := 1
  pos := by norm_num
  floor := by
    intro t ht x hx vx
    split
    · have hx₀ : 0 < (x : ℝ) := by exact_mod_cast vx.1
      rw [mul_comm]
      exact (div_le_iff₀ hx₀).mp (optimal_floor M t x)
    · exact le_rfl
  flow := by
    intro t ht x hx vx y hy vy he
    rw [ite_eq_left hx, ite_eq_left hy]
    linarith only [mul_le_mul_of_nonneg_left (optimal_edge t hx vx vy he)
      (show 0 ≤ (y : ℝ) by positivity)]

theorem optimalTest_ratio {M y : ℕ} (t : ℕ) (hy : y ≤ M) (vy : Valid y) :
    (optimalTest M).ratio t y = optimalRatio M t y := by
  have h : (y : ℝ) ≠ 0 := by exact_mod_cast vy.1.ne'
  change (if y ≤ M then (y : ℝ) * optimalRatio M t y else 1) / (y * (1 : ℝ)) = _
  rw [ite_eq_left hy, mul_one, mul_div_cancel_left₀ _ h]

private theorem floor_le {M t y : ℕ} (P : Test M) (ht : t ≤ M) (hy : y ≤ M)
    (vy : Valid y) : 1 / (y : ℝ) ≤ P.ratio t y := by
  have hc := P.pos
  have hy₀ := vy.1
  rw [Test.ratio, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (P.floor t ht y (by omega) vy)
    (show 0 ≤ (y : ℝ) by positivity)]

/-- Every test dominates the recurrence at every admissible point. -/
theorem optimal_le_at {M t y : ℕ} (P : Test M) (ht : t ≤ M) (hy : y ≤ M) (vy : Valid y) :
    (optimalTest M).ratio t y ≤ P.ratio t y := by
  rw [optimalTest_ratio t hy vy]
  induction t generalizing y with
  | zero => exact floor_le P ht hy vy
  | succ t ih =>
    rw [optimalRatio]
    apply sup'_le
    intro x hx
    rcases (mem_options vy).mp hx with rfl | ⟨hb, vx, he⟩
    · rw [optionRatio, ite_eq_left rfl]
      exact floor_le P ht hy vy
    · have hc := P.pos
      have hx₀ := vx.1
      have hy₀ := vy.1
      have hi := ih (by omega) hb vx
      rw [Test.ratio, le_div_iff₀ (by positivity)] at hi
      rw [optionRatio, ite_eq_right vx.1.ne', Test.ratio,
        div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [P.flow t ht x hb vx y hy vy he,
        mul_le_mul_of_nonneg_left hi (show 0 ≤ 3 * (y : ℝ) by positivity)]

theorem optimal_le {M : ℕ} (P : Test M) (hv : Valid M) :
    (optimalTest M).ratio M M ≤ P.ratio M M :=
  optimal_le_at P le_rfl le_rfl hv

end Collatz.Trace
