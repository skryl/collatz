import Collatz.Deadline
import Collatz.Coverage

/-!
# Transferring finite hitting times to coverage tests
-/

namespace Collatz.Deadline

open Finset Filter Topology Collatz.Mean
open scoped Classical

/-- No member reaches one by ordinary step k. -/
def Miss (k D n : ℕ) : Prop := ∀ i < D, ¬ By k 1 (n+i)

theorem unlimited_le (k D X : ℕ) : count (Misses D) X ≤ count (Miss k D) X := by
  apply count_mono
  rintro n _ _ hm i hi ⟨j,_,he⟩
  exact hm i hi ⟨j, he⟩

theorem first_le (k D X : ℕ) (hd : 1 ≤ D) :
    count (Miss k D) X ≤ count Fails X + count (Late k 1) X := by
  refine le_trans ?_ (count_or_le _ _ _)
  apply count_mono
  intro n _ _ hn
  by_cases h : Reaches n
  · exact Or.inr ⟨h, by simpa using hn 0 hd⟩
  exact Or.inl h

def Captures (k : ℕ → ℕ) : Prop :=
  Tendsto (fun X => (count (Late (k X) 1) X : ℝ) / X) atTop (𝓝 0)

/-- At any width the only possible extra cost over failure at
the first member is captured by its late-visit rate. -/
theorem windows_of_late {h : ℝ} (hh : HasDensity Reaches h)
    {k : ℕ → ℕ} (hk : Captures k) {D : ℕ → ℕ} (hd : ∀ X, 1 ≤ D X)
    (hw : Tendsto (fun X => (count (Misses (D X)) X : ℝ)/X) atTop (𝓝 (1-h))) :
    Tendsto (fun X => (count (Miss (k X) (D X)) X : ℝ)/X) atTop (𝓝 (1-h)) := by
  have hf : Tendsto (fun X => (count Fails X : ℝ)/X) atTop (𝓝 (1-h)) := hh.compl
  have hl := hf.add hk
  rw [add_zero] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hw hl
  · intro X
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (unlimited_le _ _ _)) (by positivity)
  · intro X
    change _ ≤ (_:ℝ)/X + (_:ℝ)/X
    rw [← add_div, ← Nat.cast_add]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (first_le _ _ _ (hd X))) (by positivity)

theorem short_windows {k : ℕ → ℕ} (hk : Captures k) :
    ∃ h : ℝ, 0 < h ∧ h ≤ 1 ∧ (h = 1 ↔ Conjecture) ∧ HasDensity Reaches h ∧
      ∀ D : ℕ → ℕ, (∀ X, 1 ≤ D X) →
        Tendsto (fun X => ((D X).log2 : ℝ) / Real.sqrt X.log2) atTop (𝓝 0) →
        Tendsto (fun X => (count (Miss (k X) (D X)) X : ℝ)/X) atTop (𝓝 (1-h)) := by
  obtain ⟨h,hp,hu,he,hh,hw⟩ := subcritical_coverage
  exact ⟨h,hp,hu,he,hh,fun D hd hs => windows_of_late hh hk hd (hw D hd hs)⟩

theorem short_209 :
    ∃ h : ℝ, 0 < h ∧ h ≤ 1 ∧ (h = 1 ↔ Conjecture) ∧ HasDensity Reaches h ∧
      ∀ D : ℕ → ℕ, (∀ X, 1 ≤ D X) →
        Tendsto (fun X => ((D X).log2 : ℝ) / Real.sqrt X.log2) atTop (𝓝 0) →
        Tendsto (fun X => (count (Miss (time X) (D X)) X : ℝ)/X) atTop (𝓝 (1-h)) :=
  short_windows (fixed_late 1)

/-- A finite test attached to each endpoint X. -/
def Sparse (k D : ℕ → ℕ) : Prop :=
  ∀ d N : ℕ, ∃ X ≥ N, d * count (Miss (k X) (D X)) X < X

theorem unlimited_sparse {D k : ℕ → ℕ} (h : Sparse k D) : SparseWindows D := by
  intro d N
  obtain ⟨X,hX,hc⟩ := h d N
  exact ⟨X,hX,lt_of_le_of_lt (Nat.mul_le_mul_left _ (unlimited_le _ _ _)) hc⟩

/-- If every start eventually hits, almost every window already has
a hit by the given clock, even for a width of one. -/
theorem full_of_conjecture {D k : ℕ → ℕ} (hd : ∀ X, 1 ≤ D X)
    (hk : Captures k) (h : Conjecture) :
    ∀ d : ℕ, ∃ N, ∀ X ≥ N, d * count (Miss (k X) (D X)) X < X := by
  intro d
  unfold Captures at hk
  have hv : Tendsto (fun X => (d:ℝ)*((count (Late (k X) 1) X : ℝ)/X)) atTop (𝓝 0) :=
    by simpa only [mul_zero] using hk.const_mul (d:ℝ)
  have he := hv.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))
  apply eventually_atTop.1
  filter_upwards [he, eventually_ge_atTop (1:ℕ)] with X hx hp
  have hc : count (Miss (k X) (D X)) X ≤ count (Late (k X) 1) X := by
    apply count_mono
    intro n hn _ hm
    exact ⟨h _ hn, by simpa using hm 0 (hd _)⟩
  refine lt_of_le_of_lt (Nat.mul_le_mul_left _ hc) ?_
  change (d:ℝ) * (_/_) < 1 at hx
  rw [← mul_div_assoc, div_lt_iff₀ (by exact_mod_cast hp : (0:ℝ) < X), one_mul] at hx
  exact_mod_cast hx

theorem critical_iff {A : ℝ} (hA : 0 < A) {k : ℕ → ℕ} (hk : Captures k) :
    Sparse k (criticalWidth A) ↔ Conjecture := by
  constructor
  · exact fun hw => conjecture_of_critical_windows hA (unlimited_sparse hw)
  intro hc d N
  obtain ⟨N₀,hN⟩ := full_of_conjecture (criticalWidth_pos hA.le) hk hc d
  exact ⟨N + N₀, by omega, hN _ (by omega)⟩

theorem critical_209_iff {A : ℝ} (hA : 0 < A) :
    Sparse time (criticalWidth A) ↔ Conjecture :=
  critical_iff hA (fixed_late 1)

end Collatz.Deadline
