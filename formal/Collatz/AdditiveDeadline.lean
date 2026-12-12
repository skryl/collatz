import Collatz.AdditiveWays
import Collatz.ClockCoverage

/-!
# Three finite deadlines at one prescribed sum
-/

namespace Collatz.Additive

open Finset Filter Topology Mean Passage
open scoped Classical

open Clock MeasureTheory ProbabilityTheory

variable {R : ℕ} {a b h : ℝ} {P : ℕ → Prop} {s : ℕ → ℝ} {E : ℕ → ℕ → Prop}

private theorem no_zero (ht : Tracks R a b P s E) (k n : ℕ) :
    hit E k n = flag (E k) n := by
  by_cases hh : E k n
  · have hn : 0 < n := Nat.pos_of_ne_zero (by
      intro h
      exact ht.zero (h ▸ ((ht.event k n).mp hh).1))
    simp [hit,flag,hn,hh]
  · simp [hit,flag,hh]

/-- Independent clock cutoffs may be used on the three coordinates.
The equation is exact, with no averaging in its right hand side. -/
theorem clock_ways (ht : Tracks R a b P s E) (hh : h ∈ Set.Icc (0:ℝ) 1)
    (hp : HasDensity P h) (hr : 0 < rate a b) (u v w : ℕ → ℕ) {x y z : ℝ}
    (hx : Tendsto (cutoff a b u) atTop (𝓝 x))
    (hy : Tendsto (cutoff a b v) atTop (𝓝 y))
    (hz : Tendsto (cutoff a b w) atTop (𝓝 z)) :
    Tendsto (fun N => proportion N (E (u (N+1))) (E (v (N+1))) (E (w (N+1)))) atTop
      (𝓝 (h * gaussian a b x * (h * gaussian a b y) * (h * gaussian a b z))) := by
  let cen := fun (N k : ℕ) => h * gaussian a b (displacement a b (N+1) k)
  have hlim {k : ℕ → ℕ} {t : ℝ} (hf : Tendsto (cutoff a b k) atTop (𝓝 t)) :
      Tendsto (fun N => cen N (k (N+1))) atTop (𝓝 (h*gaussian a b t)) :=
    tendsto_const_nhds.mul (((gaussian_curve ht.nontrivial).cont.tendsto t).comp
      (hf.comp (tendsto_add_atTop_nat 1)))
  refine ways_limit (P := fun N => E (u (N+1))) (Q := fun N => E (v (N+1)))
    (R := fun N => E (w (N+1))) ?_ (hlim hx) (hlim hy) (hlim hz)
  intro ε he
  have hm := clock_approx ht hh hp hr
  obtain ⟨L,hL⟩ := eventually_atTop.1 (hm.products hm hm ε he)
  filter_upwards [eventually_ge_atTop L] with N hn
  have hi := hL (N+1) (by omega) (u (N+1)) (v (N+1)) (w (N+1))
  simp_rw [no_zero ht] at hi
  exact hi

theorem gaussian_positive {a b : ℝ} (ha : amplitude a b ≠ 0) (t : ℝ) :
    0 < gaussian a b t := by
  have hv : (Clock.variance a b).toNNReal ≠ 0 :=
    (Real.toNNReal_pos.mpr (Clock.variance_pos ha)).ne'
  apply lt_of_le_of_ne measureReal_nonneg
  intro he
  have hm := gaussianReal_absolutelyContinuous' 0 hv
    ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp he.symm)
  rw [Real.volume_Iic] at hm
  exact ENNReal.top_ne_zero hm

/-- Ordered positive representations by three starts all reaching
one by the specified ordinary deadline. -/
noncomputable def early (t : ℝ) (N : ℕ) : ℝ :=
  let P := Deadline.By (rounded 1 1 t (N+1)) 1
  proportion N P P P

theorem early_limit (hp : HasDensity Reaches h) (t : ℝ) :
    Tendsto (early t) atTop (𝓝 ((h * gaussian 1 1 t)^3)) := by
  have hh : h ∈ Set.Icc (0:ℝ) 1 := isClosed_Icc.mem_of_tendsto ((density_iff _ _).mp hp)
    (Eventually.of_forall fun N => avg_bound N _ (flag_bound Reaches))
  have hu := rounded_cutoff positive_rates.1 t
  rw [pow_succ,pow_two]
  exact clock_ways ordinary hh hp positive_rates.1 _ _ _ hu hu hu

/-- This holds for every fixed number of standard deviations before
the center as well as at and after the center. -/
theorem early_basis (t : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∃ i j k : ℕ, i+j+k=N ∧
      (0 < i ∧ Deadline.By (rounded 1 1 t (N+1)) 1 i) ∧
      (0 < j ∧ Deadline.By (rounded 1 1 t (N+1)) 1 j) ∧
      (0 < k ∧ Deadline.By (rounded 1 1 t (N+1)) 1 k) := by
  obtain ⟨u,hu,_,_,hd,_⟩ := subcritical_coverage
  have hg := gaussian_positive ordinary.nontrivial t
  have hp : 0 < (u * gaussian 1 1 t)^3 := by positivity
  filter_upwards [(early_limit hd t).eventually (lt_mem_nhds hp)] with N hn
  exact (proportion_pos _ _ _ _).mp hn

theorem central_iff : Tendsto (early 0) atTop (𝓝 (1/8)) ↔ Conjecture := by
  obtain ⟨u,hu,_,he,hd,_⟩ := subcritical_coverage
  have ht := early_limit hd 0
  rw [gaussian_half ordinary.nontrivial] at ht
  refine ⟨fun hs => he.mp ?_,fun hc => ?_⟩
  · have hx : (u*(1/2))^3 = (1/2:ℝ)^3 := (tendsto_nhds_unique ht hs).trans (by norm_num)
    have hy := (pow_left_inj₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp hx
    linarith
  · rw [he.mpr hc] at ht
    norm_num at ht
    exact ht

end Collatz.Additive
