import Collatz.Trace

/-!
# Lower bounds along finite odd Collatz paths

An inverse flow inequality propagates the smaller of the current ratio
and the contribution of a second branch. Over M successive steps below
the ceiling M, it also supplies a positive bound independent of the start.
-/

namespace Collatz.Trace

private theorem Test.propagate {M t x y : ℕ} (P : Test M)
    (ht : t < M) (hx : x ≤ M) (vx : Valid x) (hy : y ≤ M) (vy : Valid y)
    (he : Edge x y) {r s : ℝ} (hr : r ≤ P.ratio t x)
    (hs : (3 * (x : ℝ) + 1) * s ≤ 3 * x * r + 3 / 16) :
    s ≤ P.ratio (t + 1) y := by
  have hc := P.pos
  have hx₀ := vx.1
  have hy₀ := vy.1
  rw [Test.ratio, le_div_iff₀ (by positivity)] at hr ⊢
  apply le_of_mul_le_mul_left _ (show 0 < 3 * (x : ℝ) + 1 by positivity)
  linarith only [P.flow t ht x hx vx y hy vy he,
    mul_le_mul_of_nonneg_left hs (show 0 ≤ (y : ℝ) * P.c by positivity),
    mul_le_mul_of_nonneg_left hr (show 0 ≤ 3 * (y : ℝ) by positivity)]

private theorem Test.initial_bound {M t x : ℕ} (P : Test M)
    (ht : t ≤ M) (hx : x ≤ M) (vx : Valid x) :
    1 / (x : ℝ) ≤ P.ratio t x := by
  have hc := P.pos
  have hx₀ := vx.1
  rw [Test.ratio, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (P.floor t ht x (by omega) vx)
    (show 0 ≤ (x : ℝ) by positivity)]

/-- Each step contributes at least the increment needed for the linear
lower bound 3i/(64M) up to time M. -/
theorem Test.long_path {M : ℕ} (P : Test M) (hM : 0 < M) (p : ℕ → ℕ)
    (hv : ∀ i, Valid (p i)) (he : ∀ i, Edge (p i) (p (i+1)))
    (hb : ∀ i ≤ M, p i ≤ M) : (3 : ℝ) / 64 ≤ P.ratio M (p M) := by
  let f (i : ℕ) := 3 * (i : ℝ) / (64 * M)
  have hm : 0 < 64 * (M : ℝ) := by positivity
  have hf (i : ℕ) : f i * (64 * M) = 3 * (i : ℝ) := div_mul_cancel₀ _ hm.ne'
  have h (i : ℕ) (hi : i ≤ M) : f i ≤ P.ratio i (p i) := by
    induction i with
    | zero =>
      apply le_trans _ (P.initial_bound hi (hb 0 hi) (hv 0))
      simp only [f, Nat.cast_zero, mul_zero, zero_div]
      positivity
    | succ i ih =>
      apply P.propagate hi (hb i (by omega)) (hv i) (hb (i+1) hi) (hv (i+1))
        (he i) (ih (by omega))
      apply le_of_mul_le_mul_right _ hm
      rw [add_mul (3 * (p i : ℝ) * f i), mul_assoc (3 * (p i : ℝ) + 1),
        mul_assoc (3 * (p i : ℝ)) (f i), hf, hf, Nat.cast_succ]
      have hi' : (i : ℝ) + 1 ≤ M := by exact_mod_cast hi
      have hp : (p i : ℝ) ≤ M := by exact_mod_cast hb i (by omega)
      linarith only [hi', hp]
  have heq : (3 : ℝ) / 64 = f M := by
    apply mul_right_cancel₀ hm.ne'
    rw [hf]
    ring
  exact heq.trans_le (h M le_rfl)

/-- Start the path at depth M−j. Taking the smaller initial bound
and branch contribution prevents any loss over j successive edges. -/
theorem Test.short_path {M j : ℕ} (P : Test M) (hj : j ≤ M) (p : ℕ → ℕ)
    (hv : ∀ i, Valid (p i)) (he : ∀ i, Edge (p i) (p (i+1)))
    (hb : ∀ i ≤ j, p i ≤ M) :
    min (1 / (p 0 : ℝ)) (3 / 16) ≤ P.ratio M (p j) := by
  let r := min (1 / (p 0 : ℝ)) (3 / 16)
  have hr : r ≤ 3 / 16 := min_le_right _ _
  have h (i : ℕ) (hi : i ≤ j) : r ≤ P.ratio (M - j + i) (p i) := by
    induction i with
    | zero =>
      exact (min_le_left _ _).trans (P.initial_bound (by omega) (hb 0 hi) (hv 0))
    | succ i ih =>
      rw [← Nat.add_assoc]
      apply P.propagate (by omega) (hb i (by omega)) (hv i) (hb (i+1) hi) (hv (i+1))
        (he i) (ih (by omega))
      linarith only [hr]
  simpa only [Nat.sub_add_cancel hj] using h j le_rfl

end Collatz.Trace
