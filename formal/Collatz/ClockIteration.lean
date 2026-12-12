import Collatz.ClockComparison

/-!
# An error bound uniform in phase and frequency
-/

namespace Collatz.Clock

open Finset Filter Topology Collatz.Passage
open scoped Classical


noncomputable def alpha := Real.log 3 / Real.log 2
noncomputable def drift := 1 - alpha/2
noncomputable def rate (a b : ℝ) := (a+b/2)/drift
noncomputable def amplitude (a b : ℝ) := b+rate a b*alpha
noncomputable def damping (a b : ℝ) := amplitude a b ^ 2 / (8*drift)

/-- The variance per bit in the Gaussian approximation. -/
noncomputable def variance (a b : ℝ) := amplitude a b ^ 2 / (4*drift)

theorem drift_pos : 0 < drift := by
  unfold drift alpha
  linarith [alpha_lt_two]

theorem damping_nonneg (a b : ℝ) : 0 ≤ damping a b :=
  div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) drift_pos.le)

theorem variance_pos {a b : ℝ} (ha : amplitude a b ≠ 0) : 0 < variance a b :=
  div_pos (sq_pos_of_ne_zero ha) (mul_pos (by norm_num) drift_pos)

theorem variance_eq (a b : ℝ) : variance a b = 2*damping a b := by
  unfold variance damping
  have hd := drift_pos
  field_simp
  ring

private theorem inv_sqrt_anti {D : ℝ} (hd : 0 ≤ D) {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    D / Real.sqrt n ≤ D / Real.sqrt m :=
  div_le_div_of_nonneg_left hd (Real.sqrt_pos.mpr (by positivity))
    (Real.sqrt_le_sqrt (Nat.cast_le.mpr hmn))

/-- Specify a terminal rank V and a frequency u. Uniform control over
the whole strip [V,2V] propagates over every larger sample for which
the rescaled frequency remains bounded. -/
theorem iteration (a b : ℝ) {h B : ℝ} (hh : h ∈ Set.Icc (0:ℝ) 1) (hb : 0 < B) :
    ∃ D : ℝ, 0 < D ∧ ∃ V₀ : ℕ, ∀ V ≥ V₀, ∀ R ≤ V, ∀ (ε u : ℝ) (F : ℝ → ℕ → ℝ),
      0 ≤ ε → Test R (u*a) (u*b) F →
      (∀ N : ℕ, 0 < N → V ≤ bits N → bits N ≤ 2*V → ∀ θ : ℝ,
        discrepancy F h (damping a b) (rate a b) u N θ ≤ ε) →
      ∀ N : ℕ, 0 < N → V ≤ bits N → |u| * Real.sqrt (bits N) ≤ B → ∀ θ : ℝ,
        discrepancy F h (damping a b) (rate a b) u N θ ≤
          ε + D / Real.sqrt V - D / Real.sqrt (bits N) := by
  have hv := damping_nonneg a b
  obtain ⟨C,hc,hC⟩ := model_step (a := a) (b := b) (d := drift) (c := rate a b)
    (γ := amplitude a b) (v := damping a b)
    alpha_pos alpha_lt_two rfl rfl rfl rfl hh hb
  obtain ⟨D,hd,V₀,hD⟩ := clock_budget hc
  refine ⟨D,hd,V₀+1,?_⟩
  intro V hV R hr ε u F he hf hbase N
  have hvp : 0 < V := by omega
  induction N using WellFounded.induction (measure bits).wf with
  | h N ih =>
    intro hn hl hu θ
    by_cases hz : bits N ≤ 2*V
    · apply (hbase N hn hl hz θ).trans
      linarith only [inv_sqrt_anti hd.le hvp hl]
    obtain ⟨k,t,hk,hfit,hpay⟩ := hD V (by omega) (bits N) (by omega)
    let L := bits N-k/32+1
    have hvL : V ≤ L := by unfold L; omega
    have hL : L < bits N := by unfold L; omega
    let E := ε + D/Real.sqrt V - D/Real.sqrt L
    have he' : 0 ≤ E := by unfold E; linarith only [inv_sqrt_anti hd.le hvp hvL, he]
    have hs := hC k (bits N) u θ
    refine le_trans (comparison (C := C) hf hh hv hr hn hk hfit he' ?_ ?_) ?_
    · intro Y hp hy hy' φ
      have hlt : bits Y < bits N := lt_of_le_of_lt hy' hL
      have hu' : |u| * Real.sqrt (bits Y) ≤ B :=
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
          (Nat.cast_le.mpr hlt.le)) (abs_nonneg u)).trans hu
      apply (ih Y hlt hp hy hu' φ).trans
      exact sub_le_sub_left (inv_sqrt_anti hd.le (bits_pos Y) hy') _
    · intro y hy hδ
      exact hs y (by exact_mod_cast bits_pos N) (by exact_mod_cast (show k ≤ bits N by omega))
        hu hy hδ
    · unfold E
      have hj := hpay L (hvp.trans_le hvL) le_rfl
      linarith only [hj]

end Collatz.Clock
