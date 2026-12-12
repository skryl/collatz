import Collatz.CarryTreeLimit
import Collatz.CarryUniform
import Collatz.CarryHeight
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Simultaneous lower bounds for two first visits, with explicit constants
-/

namespace Collatz.Carry

open Finset Filter Topology
open scoped Classical

open Collatz.Clock

/-- Both observations are genuine first visits, including absence of
any earlier visit to 1. -/
def FirstTimes (y u v : ℕ) : Prop :=
  shortcut^[u] y = 1 ∧ (∀ i < u, shortcut^[i] y ≠ 1) ∧
  collatz^[v] y = 1 ∧ (∀ i < v, collatz^[i] y ≠ 1)

theorem times_exact {y : ℕ} (h : ReachesTarget 1 y) :
    FirstTimes y (shortcutVisit 1 y) (visit 1 y) := by
  have hs : ReachesShortcut 1 y := (reaches_iff_shortcut y).mp h
  exact ⟨shortcutVisit_spec hs, fun i hi he =>
    hi.not_ge ((shortcutVisit_le_iff 1 y i).mpr ⟨i,le_rfl,he⟩).2,
    visit_spec h, fun i hi he => hi.not_ge ((visit_le_iff 1 y i).mpr ⟨i,le_rfl,he⟩).2⟩

/-- The same ray supplies both clock limits, and the normalized height
converges to a strictly positive constant. -/
theorem long_path {κ a : ℝ} (hκ : 1 < κ) (he : entropy κ = Real.log 3)
    (ha : κ ≤ a) :
    ∃ p : Path, p.x 0 = 5 ∧ Function.Injective p.x ∧ Tendsto p.x atTop atTop ∧
      (∀ n, 1 < p.x n ∧ p.x n % 2 = 1 ∧
        FirstTimes (p.x n) (p.total n + 4) (p.total n + n + 5)) ∧
      Tendsto (fun n => (p.total n : ℝ)/n) atTop (𝓝 a) ∧
      (∃ c : ℝ, 0 < c ∧
        Tendsto (fun n => (3:ℝ)^n*p.x n/(2:ℝ)^(p.total n)) atTop (𝓝 c)) ∧
      Tendsto (fun n => (shortcutVisit 1 (p.x n):ℝ)/Real.log (p.x n))
        atTop (𝓝 (a/(a*Real.log 2-Real.log 3))) ∧
      Tendsto (fun n => (visit 1 (p.x n):ℝ)/Real.log (p.x n))
        atTop (𝓝 ((a+1)/(a*Real.log 2-Real.log 3))) := by
  obtain ⟨p,hp,ht⟩ := prescribed (x := 5) (by decide) hκ he ha
  have hg := growth_pos hκ he ha
  refine ⟨p,hp,p.inj hp,p.tends_to_top hp,?_,ht,p.positive_limit (p.inj hp) ht hg,
    p.shortcut_ratio hp ht hg,p.ordinary_ratio hp ht hg⟩
  intro n
  refine ⟨p.one_lt hp n,p.odd hp n,?_⟩
  rw [← p.shortcut_time hp, ← p.ordinary_time hp]
  exact times_exact (p.hits hp n)

/-- A rational enclosure of both limiting coefficients. -/
theorem ratio_bounds {κ : ℝ} (hκ : 1 < κ) (he : entropy κ = Real.log 3) :
    let G := κ*Real.log 2-Real.log 3
    41.677647 < κ/G ∧ κ/G < 41.677649 ∧
    67.063075 < (κ+1)/G ∧ (κ+1)/G < 67.063078 := by
  have hp := growth_pos hκ he le_rfl
  have hpos : 0 < κ := zero_lt_one.trans hκ
  have lo := mul_lt_mul_of_pos_left Real.log_two_gt_d9 hpos
  have hi := mul_lt_mul_of_pos_left Real.log_two_lt_d9 hpos
  obtain ⟨hl,hu⟩ := root_bounds hκ he
  simp only [lt_div_iff₀ hp,div_lt_iff₀ hp]
  refine ⟨?_,?_,?_,?_⟩ <;>
    linarith only [hl,hu,lo,hi,Real.log_three_lt_d9,Real.log_three_gt_d9]

/-- No unspecified root or clock hypothesis. The same two times work
in every prescribed unit class at a given ceiling. -/
theorem long_octaves (d g : ℕ → ℕ) (hg : ∀ X, 0 < g X)
    (hd : Tendsto (fun X : ℕ => (d X:ℝ)/Real.log X) atTop (𝓝 0))
    (hr : Tendsto (fun X : ℕ => (3:ℝ)^g X/Real.log X) atTop (𝓝 0)) :
    ∀ᶠ X : ℕ in atTop, ∃ u v : ℕ,
      41.677647 * Real.log X < u ∧ 67.063075 * Real.log X < v ∧
      ∀ a : ℕ, a % 3 ≠ 0 → ∃ y : Fin (2^(d X)) → ℕ, Function.Injective y ∧ ∀ j,
        X < 2*y j ∧ y j ≤ X ∧ y j%2 = 1 ∧ y j ≡ a [MOD 3^(g X)] ∧
        FirstTimes (y j) u v := by
  obtain ⟨κ,hκ,_,he,_⟩ := worst_endpoint
  have h₁ : 1 < κ := lt_trans (by norm_num : (1:ℝ)<8/5) hκ
  obtain ⟨u,v,hab,hu,hv⟩ := many_slow_octaves h₁ he le_rfl d g hg hd hr
  have h := ratio_bounds h₁ he
  filter_upwards [hab,hu.eventually (lt_mem_nhds h.1),hv.eventually (lt_mem_nhds h.2.2.1),
    eventually_gt_atTop 1] with X hX hu' hv' hp
  have hl := Real.log_pos (Nat.one_lt_cast.mpr hp : (1:ℝ) < X)
  refine ⟨u X,v X,(lt_div_iff₀ hl).mp hu',(lt_div_iff₀ hl).mp hv',?_⟩
  intro a ha
  obtain ⟨y,hi,hy⟩ := hX a ha
  refine ⟨y,hi,?_⟩
  intro j
  obtain ⟨hl',hu'',ho,hm,hh,ht,hc⟩ := hy j
  exact ⟨hl',hu'',ho,hm,ht ▸ hc ▸ times_exact hh⟩

/-- In particular every sufficiently large octave contains an odd start
with both large first visits. -/
theorem long_starts :
    ∀ᶠ X : ℕ in atTop, ∃ y u v : ℕ, X < 2*y ∧ y ≤ X ∧ y%2 = 1 ∧
      41.677647 * Real.log X < u ∧ 67.063075 * Real.log X < v ∧
      FirstTimes y u v := by
  have h := long_octaves (fun _ => 0) (fun _ => 1) (fun _ => by decide)
    (tendsto_const_nhds.div_atTop Tree.log_top)
    (tendsto_const_nhds.div_atTop Tree.log_top)
  filter_upwards [h] with X hX
  obtain ⟨u,v,hu,hv,hc⟩ := hX
  obtain ⟨y,_,hy⟩ := hc 1 (by decide)
  obtain ⟨hl,hh,ho,_,hf⟩ := hy 0
  exact ⟨y 0,u,v,hl,hh,ho,hu,hv,hf⟩

end Collatz.Carry
