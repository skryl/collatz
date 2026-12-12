import Collatz.AdditiveForms

/-!
# Average absolute error for weighted pair counts

For a progression of targets, insert the phase of each error as a
third bounded weight. The three-variable estimate then bounds the
sum of absolute errors uniformly in all coefficients.
-/

namespace Collatz.Additive

open Finset

/-- Weighted pairs in a square satisfying a single affine equation. -/
noncomputable def pairForm (N a b r t : ℕ) (f g : ℕ → ℂ) : ℂ :=
  ∑ i ∈ range N, ∑ j ∈ range N, if a*i+b*j+r=t then f i*g j else 0

/-- Summing over a progression of targets gives the three-variable form. -/
theorem sum_pairForm (N a b c r t : ℕ) (f g h : ℕ → ℂ) :
    ∑ k ∈ range N, pairForm N a b r (c*k+t) f g * h k =
      form N a b c r t f g h := by
  simp only [pairForm, sum_mul, ite_mul, zero_mul, form]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

private theorem sum_norm_of_dual (N : ℕ) (F : ℕ → ℂ) {V : ℝ}
    (H : ∀ h : ℕ → ℂ, (∀ k, ‖h k‖ ≤ 1) → ‖∑ k ∈ range N, F k * h k‖ ≤ V) :
    ∑ k ∈ range N, ‖F k‖ ≤ V := by
  let h : ℕ → ℂ := fun k => (‖F k‖ : ℂ) / F k
  have hh (k : ℕ) : ‖h k‖ ≤ 1 := by
    unfold h
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact div_self_le_one _
  have he (k : ℕ) : F k * h k = (‖F k‖ : ℂ) := by
    by_cases h₀ : F k = 0
    · simp [h, h₀]
    exact mul_div_cancel₀ _ h₀
  have hV := H h hh
  rw [sum_congr rfl (fun k _ => he k), ← Complex.ofReal_sum, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (sum_nonneg (fun _ _ => norm_nonneg _))] at hV
  exact hV

/-- One uniformly small Fourier transform suffices for cancellation
against any bounded second weight, in average absolute value. -/
theorem pair_form_bound (N a b c r t : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (f g : ℕ → ℂ) {U : ℝ} (hU : 0 ≤ U) (hf : Small N U f)
    (hg : ∀ n, ‖g n‖ ≤ 1) :
    (∑ k ∈ range N, ‖pairForm N a b r (c*k+t) f g‖) ≤ U*N := by
  apply sum_norm_of_dual
  intro h hh
  rw [sum_pairForm]
  exact form_bound N a b c r t ha hb hc f g h hU (.inl ⟨hf,hg,hh⟩)

/-- Replace both weights by constants. The absolute errors are summed
over all target indices before bounding, with no coefficient cost. -/
theorem pair_form_factor (N a b c r t : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (f g : ℕ → ℂ) (u v : ℂ) (hu : ‖u‖ ≤ 1) (hg : ∀ n, ‖g n‖ ≤ 1)
    {U : ℝ} (hU : 0 ≤ U) (hf' : Small N U (fun n => f n-u))
    (hg' : Small N U (fun n => g n-v)) :
    (∑ k ∈ range N, ‖pairForm N a b r (c*k+t) f g -
      u*v*pairForm N a b r (c*k+t) 1 1‖) ≤ 2*U*N := by
  apply sum_norm_of_dual
  intro h hh
  have hid (s : ℕ) : pairForm N a b r s f g - u*v*pairForm N a b r s 1 1 =
      pairForm N a b r s (fun n => f n-u) g +
      pairForm N a b r s (fun _ => u) (fun n => g n-v) := by
    simp only [pairForm, Pi.one_apply, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    split <;> ring
  simp only [hid, add_mul, sum_add_distrib, sum_pairForm]
  have h₁ := form_bound N a b c r t ha hb hc (fun n => f n-u) g h hU
    (.inl ⟨hf',hg,hh⟩)
  have h₂ := form_bound N a b c r t ha hb hc (fun _ => u) (fun n => g n-v) h hU
    (.inr (.inl ⟨hg',fun _ => hu,hh⟩))
  exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

end Collatz.Additive
