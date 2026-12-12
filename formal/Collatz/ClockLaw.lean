import Collatz.ClockLimit
import Collatz.ClockDistribution

/-!
# The Gaussian transition at a moving integer deadline
-/

namespace Collatz.Clock

open Finset Filter Topology Collatz.Passage
open scoped Classical


open ProbabilityTheory

noncomputable def gaussian (a b t : ℝ) : ℝ :=
  (gaussianReal 0 (variance a b).toNNReal).real (Set.Iic t)

noncomputable def cutoff (a b : ℝ) (k : ℕ → ℕ) (N : ℕ) : ℝ :=
  ((k N : ℝ) - rate a b * bits N) / Real.sqrt (bits N)

noncomputable def fraction (E : ℕ → ℕ → Prop) (k : ℕ → ℕ) (N : ℕ) : ℝ :=
  (count (E (k N)) N : ℝ) / N

/-- For a varying deadline k, test the event E at that deadline
among the positive starts through the sample endpoint. -/
structure Law (a b h : ℝ) (E : ℕ → ℕ → Prop) : Prop where
  transition : ∀ (k : ℕ → ℕ) {t : ℝ}, Tendsto (cutoff a b k) atTop (𝓝 t) →
    Tendsto (fraction E k) atTop (𝓝 (h * gaussian a b t))
  early : ∀ k, Tendsto (cutoff a b k) atTop atBot → Tendsto (fraction E k) atTop (𝓝 0)
  late : ∀ k, Tendsto (cutoff a b k) atTop atTop → Tendsto (fraction E k) atTop (𝓝 h)

variable {a b h : ℝ} {E : ℕ → ℕ → Prop} {P : ℕ → Prop} {s : ℕ → ℝ}

private theorem event_iff (a b : ℝ) (hz : ¬ P 0)
    (he : ∀ k n, E k n ↔ P n ∧ s n ≤ k) (k : ℕ → ℕ) (l : ℝ) :
    Tendsto (fraction E k) atTop (𝓝 l) ↔
      Tendsto (fun N => avg N (fun n =>
        if P n ∧ scale (rate a b) s N n ≤ cutoff a b k N then 1 else 0))
        atTop (𝓝 l) := by
  have he' (N n : ℕ) : (P n ∧ scale (rate a b) s N n ≤ cutoff a b k N) ↔ E (k N) n := by
    have hp : 0 < Real.sqrt (bits N) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (bits_pos N))
    rw [he, scale, cutoff, div_le_div_iff_of_pos_right hp, sub_le_sub_iff_right]
  simp only [he']
  exact count_iff_avg (fun N => E (k N)) (fun N h => hz ((he _ _).mp h).1) _

theorem Additive.law {R : ℕ} (hs : Additive R a b P s)
    (hz : ¬ P 0) (hh : h ∈ Set.Icc (0:ℝ) 1) (hp : Mean.HasDensity P h)
    (ha : amplitude a b ≠ 0) (he : ∀ k n, E k n ↔ P n ∧ s n ≤ k) :
    Law a b h E := by
  have ht := hs.cos_limit hz hh hp
  have hv := variance_pos ha
  let z := scale (rate a b) s
  constructor
  · intro k t hk
    apply (event_iff a b hz he _ _).mpr
    have hl := tendsto_cdf_of_cos_moving P z hh.1 hh.2 hv ht hk
    rw [gaussian, Real.toNNReal_of_nonneg hv.le]
    exact hl
  · intro k hk
    apply (event_iff a b hz he _ _).mpr
    exact tendsto_cdf_of_cos_atBot P z hh.1 hh.2 hv ht hk
  · intro k hk
    apply (event_iff a b hz he _ _).mpr
    exact tendsto_cdf_of_cos_atTop P z hh.1 hh.2 hv ht hk

theorem Law.before_rate (hl : Law a b h E) (k : ℕ → ℕ) {c : ℝ} (hc : c < rate a b)
    (hk : Tendsto (fun N => (k N : ℝ) / bits N) atTop (𝓝 c)) :
    Tendsto (fraction E k) atTop (𝓝 0) :=
  hl.early k (threshold_atBot k hc hk)

theorem Law.after_rate (hl : Law a b h E) (k : ℕ → ℕ) {c : ℝ} (hc : rate a b < c)
    (hk : Tendsto (fun N => (k N : ℝ) / bits N) atTop (𝓝 c)) :
    Tendsto (fraction E k) atTop (𝓝 h) :=
  hl.late k (threshold_atTop k hc hk)

end Collatz.Clock
