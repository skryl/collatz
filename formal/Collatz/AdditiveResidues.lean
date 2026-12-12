import Collatz.AdditiveRegular
import Collatz.AdditivePowers
import Mathlib.Analysis.Complex.Basic

/-!
# Group an exponential sum by its source residues
-/

namespace Collatz.Additive

open Finset Filter Topology Mean Passage
open scoped Classical

noncomputable def centered (f : ℕ → ℝ) (μ : ℝ) (n : ℕ) : ℂ :=
  ((f n - μ : ℝ) : ℂ)

theorem centered_le {f : ℕ → ℝ} (hf : ∀ n, f n ∈ Set.Icc (0:ℝ) 1)
    {μ : ℝ} (hm : μ ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    ‖centered f μ n‖ ≤ 1 := by
  rw [centered,Complex.norm_real,Real.norm_eq_abs,abs_le]
  obtain ⟨h₁,h₂⟩ := hf n
  obtain ⟨h₃,h₄⟩ := hm
  constructor <;> linarith

theorem centered_diff (f : ℕ → ℝ) (μ : ℝ) (m n : ℕ) :
    ‖centered f μ m - centered f μ n‖ = |f m - f n| := by
  rw [centered,centered,← Complex.ofReal_sub,Complex.norm_real, Real.norm_eq_abs,
    sub_sub_sub_cancel_right]

/-- Split a product interval into progressions, retaining the phase
of the initial residue in each progression. -/
theorem by_residue (F : ℕ → ℂ) (z : ℂ) (q M : ℕ) :
    (∑ n ∈ range (q*M), F n*z^n) =
      ∑ r ∈ range q, z^r * ∑ n ∈ range M, F (q*n+r)*(z^q)^n := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Nat.mul_succ,sum_range_add,ih]
    simp_rw [sum_range_succ _ M,mul_add,sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro r _
    rw [pow_add,pow_mul]
    ring

theorem tail (F : ℕ → ℂ) (hF : ∀ n, ‖F n‖ ≤ 1) (z : ℂ) (hz : ‖z‖ = 1)
    {N M : ℕ} (hm : M ≤ N) :
    ‖∑ n ∈ range N, F n*z^n‖ ≤ ‖∑ n ∈ range M, F n*z^n‖ + (N-M:ℝ) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [sum_range_add,Nat.cast_add,add_sub_cancel_left]
  apply (norm_add_le _ _).trans
  apply add_le_add le_rfl
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ ∈ range k, (1:ℝ) := by
      apply sum_le_sum
      intro i _
      rw [norm_mul,norm_pow,hz,one_pow,mul_one]
      exact hF _
    _ = _ := by simp

variable {ι : Type} {f : ι → ℕ → ℝ}

/-- Each residue class contributes the same short sum up to a small
absolute error. The threshold works simultaneously for all members
of the family, centers and unit frequencies. -/
theorem Regular.residues (h : Regular f) (q : ℕ) (hq : Power23 q)
    (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ M in atTop, ∀ i : ι, ∀ μ : ℝ, ∀ z : ℂ, ‖z‖ = 1 →
      ‖∑ n ∈ range (q*M), centered (f i) μ n * z^n‖ ≤
        q * (‖∑ n ∈ range M, centered (f i) μ n * (z^q)^n‖ + δ*M) := by
  have hall : ∀ᶠ M in atTop, ∀ r ∈ range q, ∀ i,
      (∑ n ∈ range M, |f i (q*n+r) - f i n|) ≤ δ*M := by
    apply (eventually_all_finset _).mpr
    intro r _
    obtain ⟨a,b,rfl⟩ := hq
    exact eventually_atTop.2 (h.dilate a b r δ hd)
  filter_upwards [hall] with M hM
  intro i μ z hz
  let F := centered (f i) μ
  let U := ∑ n ∈ range M, F n * (z^q)^n
  have hr (r : ℕ) (hn : r ∈ range q) :
      ‖z^r * ∑ n ∈ range M, F (q*n+r)*(z^q)^n‖ ≤ ‖U‖ + δ*M := by
    rw [norm_mul,norm_pow,hz,one_pow,one_mul]
    apply sub_le_iff_le_add'.mp
    apply (norm_sub_norm_le _ U).trans
    unfold U
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((sum_le_sum ?_).trans (hM r hn i))
    intro n _
    rw [← sub_mul,norm_mul,norm_pow,norm_pow,hz,one_pow,one_pow,mul_one]
    exact (centered_diff _ _ _ _).le
  rw [by_residue]
  exact ((norm_sum_le _ _).trans (sum_le_sum hr)).trans_eq (by
    rw [sum_const,card_range,nsmul_eq_mul])

private theorem shift (F : ℕ → ℂ) (hF : ∀ n, ‖F n‖ ≤ 1) (z : ℂ)
    (hz : ‖z‖ = 1) (N : ℕ) :
    ‖1-z‖ * ‖∑ n ∈ range N, F n*z^n‖ ≤
      2 + ∑ n ∈ range N, ‖F (n+1) - F n‖ := by
  have ht := (sum_range_succ (fun n => F n*z^n) N).symm.trans
    (sum_range_succ' (fun n => F n*z^n) N)
  simp only [pow_zero,mul_one] at ht
  have hid : (1-z) * ∑ n ∈ range N, F n*z^n =
      F 0-F N*z^N + z * ∑ n ∈ range N, (F (n+1)-F n)*z^n := by
    have hh : z * ∑ n ∈ range N, (F (n+1)-F n)*z^n =
        (∑ n ∈ range N, F (n+1)*z^(n+1)) - z*∑ n ∈ range N, F n*z^n := by
      rw [mul_sum, mul_sum,← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      rw [pow_succ]
      ring
    rw [hh]
    linear_combination ht
  rw [← norm_mul,hid]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · apply (norm_sub_le _ _).trans
    rw [norm_mul,norm_pow,hz,one_pow,mul_one]
    linarith [hF 0,hF N]
  · rw [norm_mul,hz,one_mul]
    apply (norm_sum_le _ _).trans
    exact (sum_congr rfl fun i _ => by rw [norm_mul,norm_pow,hz,one_pow,mul_one]).le

/-- Mean agreement with the next input bounds frequencies away from one. -/
theorem Regular.high (h : Regular f) (Q : ℕ) (hQ : 0 < Q) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ N in atTop, ∀ i : ι, ∀ μ ∈ Set.Icc (0:ℝ) 1, ∀ z : ℂ, ‖z‖ = 1 →
      1/2 ≤ (Q:ℝ)*‖1-z‖ →
      ‖∑ n ∈ range N, centered (f i) μ n * z^n‖ ≤ ε*N := by
  let δ := ε/(4*Q)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨N₀,h₀⟩ := h.dilate 0 0 1 δ hd
  obtain ⟨L,hl⟩ := exists_nat_gt (2/δ)
  filter_upwards [eventually_ge_atTop N₀,eventually_ge_atTop L] with N hn hl'
  intro i μ hm z hz hq
  have hδ : 2 ≤ δ*N := (div_le_iff₀' hd).mp (hl.le.trans (Nat.cast_le.mpr hl'))
  let F := centered (f i) μ
  have hs : ‖1-z‖ * ‖∑ n ∈ range N, F n*z^n‖ ≤ δ*N+δ*N := by
    apply (shift F (centered_le (h.bound i) hm) z hz N).trans
    apply add_le_add hδ
    simpa only [pow_zero,one_mul,centered_diff,F] using h₀ _ hn i
  calc
    _ ≤ (2*(Q:ℝ)*‖1-z‖) * ‖∑ n ∈ range N, F n*z^n‖ :=
      le_mul_of_one_le_left (norm_nonneg _) (by linarith)
    _ = (2*(Q:ℝ))*(‖1-z‖ * ‖∑ n ∈ range N, F n*z^n‖) := mul_assoc _ _ _
    _ ≤ (2*(Q:ℝ))*(δ*N+δ*N) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by unfold δ; field_simp; ring

end Collatz.Additive
