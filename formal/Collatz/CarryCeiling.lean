import Collatz.CarryRatios
import Collatz.CarryPrescribed

/-!
# A simultaneous slow example below every sufficiently large ceiling

Take the index immediately before a path first exceeds X. The path need
not be increasing. Positive exponential growth on its logarithmic scale
makes the logarithm at this index asymptotic to log X.
-/

namespace Collatz.Carry

open Filter
open scoped Topology

namespace Path

theorem tends_to_top (p : Path) (h : p.x 0 = 5) : Tendsto p.x atTop atTop := by
  simpa only [Nat.cofinite_eq_atTop] using (p.inj h).tendsto_cofinite

private theorem above (p : Path) (h : p.x 0 = 5) (X : ℕ) : ∃ n, X < p.x n :=
  ((p.tends_to_top h).eventually (eventually_gt_atTop X)).exists

noncomputable def edgeIndex (p : Path) (h : p.x 0 = 5) (X : ℕ) : ℕ :=
  Nat.find (p.above h X) - 1

theorem edge_spec (p : Path) (h : p.x 0 = 5) {X : ℕ} (hX : 5 ≤ X) :
    p.x (p.edgeIndex h X) ≤ X ∧ X < p.x (p.edgeIndex h X+1) := by
  have hs := Nat.find_spec (p.above h X)
  have hn : 0 < Nat.find (p.above h X) := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, h] at hs
    omega
  unfold edgeIndex
  rw [Nat.sub_add_cancel hn]
  exact ⟨not_lt.mp (Nat.find_min (p.above h X) (by omega)), hs⟩

theorem edge_tends_to_top (p : Path) (h : p.x 0 = 5) :
    Tendsto (p.edgeIndex h) atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [eventually_ge_atTop 5,
    eventually_ge_atTop ((Finset.range (k+1)).sup p.x)] with X hX hx
  by_contra! hl
  have hi : p.edgeIndex h X + 1 ∈ Finset.range (k+1) := Finset.mem_range.mpr (by omega)
  exact (p.edge_spec h hX).2.not_ge ((Finset.le_sup (f := p.x) hi).trans hx)

private theorem shifted_growth {f : ℕ → ℝ} {g : ℝ}
    (h : Tendsto (fun n : ℕ => f n / n) atTop (𝓝 g)) :
    Tendsto (fun n : ℕ => f (n+1) / n) atTop (𝓝 g) := by
  have hh := (h.comp (tendsto_add_atTop_nat 1)).mul
    ((tendsto_const_nhds (x := (1:ℝ))).add (tendsto_const_div_atTop_nhds_zero_nat 1))
  rw [add_zero, mul_one] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  change f (n+1) / (↑(n+1 : ℕ) : ℝ) * (1+1/(n:ℝ)) = _
  push_cast
  field_simp

theorem edge_log (p : Path) (h : p.x 0 = 5) {g : ℝ} (hg : 0 < g)
    (hl : Tendsto (fun n : ℕ => Real.log (p.x n)/n) atTop (𝓝 g)) :
    Tendsto (fun X : ℕ => Real.log (p.x (p.edgeIndex h X)) / Real.log X)
      atTop (𝓝 1) := by
  have hi := p.edge_tends_to_top h
  have hlow := hl.comp hi
  have hhigh := (shifted_growth (f := fun n => Real.log (p.x n)) hl).comp hi
  have hc : Tendsto (fun X : ℕ => Real.log X / (p.edgeIndex h X : ℝ)) atTop (𝓝 g) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh
    · filter_upwards [eventually_ge_atTop 5] with X hX
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact Real.log_le_log (by exact_mod_cast p.x_pos _) (by exact_mod_cast (p.edge_spec h hX).1)
    · filter_upwards [eventually_ge_atTop 5] with X hX
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact Real.log_le_log (by exact_mod_cast (show 0 < X by omega))
        (by exact_mod_cast (p.edge_spec h hX).2.le)
  have hh := hlow.div hc hg.ne'
  rw [div_self hg.ne'] at hh
  refine hh.congr' ?_
  filter_upwards [hi.eventually (eventually_gt_atTop 0)] with X hX
  exact div_div_div_cancel_right₀ (by exact_mod_cast hX.ne' : (p.edgeIndex h X:ℝ) ≠ 0) _ _

theorem edge_ratio (p : Path) (h : p.x 0 = 5) {g b : ℝ} (hg : 0 < g)
    (hl : Tendsto (fun n : ℕ => Real.log (p.x n)/n) atTop (𝓝 g))
    {f : ℕ → ℝ} (hf : Tendsto (fun n => f (p.x n) / Real.log (p.x n)) atTop (𝓝 b)) :
    Tendsto (fun X : ℕ => f (p.x (p.edgeIndex h X)) / Real.log X) atTop (𝓝 b) := by
  have hh := (hf.comp (p.edge_tends_to_top h)).mul (p.edge_log h hg hl)
  rw [mul_one] at hh
  refine hh.congr' (Eventually.of_forall (fun X => ?_))
  exact div_mul_div_cancel₀ (Real.log_pos (by exact_mod_cast p.one_lt h (p.edgeIndex h X))).ne'

end Path

/-- A single selection of odd unit visitors valid simultaneously
for all ceilings, with three asymptotic equalities. -/
theorem slow_selection {κ a : ℝ} (hκ : 1 < κ) (he : entropy κ = Real.log 3)
    (ha : κ ≤ a) :
    ∃ v : ℕ → ℕ,
      (∀ X : ℕ, 5 ≤ X → 1 < v X ∧ v X ≤ X ∧ v X % 2 = 1 ∧ v X % 3 ≠ 0 ∧
        ReachesTarget 1 (v X)) ∧
      Tendsto (fun X => Real.log (v X) / Real.log X) atTop (𝓝 1) ∧
      Tendsto (fun X => (Clock.shortcutVisit 1 (v X) : ℝ) / Real.log X)
        atTop (𝓝 (a/(a*Real.log 2-Real.log 3))) ∧
      Tendsto (fun X => (Clock.visit 1 (v X) : ℝ) / Real.log X)
        atTop (𝓝 ((a+1)/(a*Real.log 2-Real.log 3))) := by
  obtain ⟨p, hp, ht⟩ := prescribed (x := 5) (by decide) hκ he ha
  have hg := growth_pos hκ he ha
  have hl := p.log_limit (p.inj hp) ht
  refine ⟨fun X => p.x (p.edgeIndex hp X), ?_, p.edge_log hp hg hl,
    p.edge_ratio hp hg hl (f := fun x => Clock.shortcutVisit 1 x) (p.shortcut_ratio hp ht hg),
    p.edge_ratio hp hg hl (f := fun x => Clock.visit 1 x) (p.ordinary_ratio hp ht hg)⟩
  intro X hX
  exact ⟨p.one_lt hp _, (p.edge_spec hp hX).1, p.odd hp _, p.unit _, p.hits hp _⟩

/-- The lower direction for the two predicted extremal coefficients.
The same terminating start meets both inequalities, normalized by the
logarithm of the search ceiling. -/
theorem slow_ceiling {κ : ℝ} (hκ : 1 < κ) (he : entropy κ = Real.log 3)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∃ v : ℕ,
      1 < v ∧ v ≤ X ∧ v % 2 = 1 ∧ v % 3 ≠ 0 ∧ ReachesTarget 1 v ∧
      (1-ε)*Real.log X < Real.log v ∧
      (κ/(κ*Real.log 2-Real.log 3)-ε)*Real.log X < (Clock.shortcutVisit 1 v : ℝ) ∧
      ((κ+1)/(κ*Real.log 2-Real.log 3)-ε)*Real.log X < (Clock.visit 1 v : ℝ) := by
  obtain ⟨v, hv, hl, hs, ho⟩ := slow_selection hκ he le_rfl
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop 5, hl.eventually (lt_mem_nhds (sub_lt_self _ hε)),
    hs.eventually (lt_mem_nhds (sub_lt_self _ hε)),
    ho.eventually (lt_mem_nhds (sub_lt_self _ hε))] with X hX h₁ h₂ h₃
  have hlog : 0 < Real.log X := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  obtain ⟨h₄, h₅, h₆, h₇, h₈⟩ := hv X hX
  exact ⟨v X, h₄, h₅, h₆, h₇, h₈, (lt_div_iff₀ hlog).mp h₁,
    (lt_div_iff₀ hlog).mp h₂, (lt_div_iff₀ hlog).mp h₃⟩

end Collatz.Carry
