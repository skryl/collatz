import Collatz.IntersectionComparison
import Collatz.PhaseGap
import Collatz.ClockTail
import Collatz.MeanCoverage

/-!
# The limiting component mass and the two critical deadlines
-/

namespace Collatz.Intersection

open Finset Filter Topology Clock Mean Function
open scoped Classical

open Phase Branch

variable {a : ℕ → ℝ} {f g : ℕ → ℕ}

theorem component_bounds (hd : ∀ z, HasDensity (Component z) (a z)) (hs : HasSum a 1) :
    a 1 ^ 2 ≤ (∑' m, a m ^ 2) ∧
    (∑' m, a m ^ 2) ≤ a 1 ^ 2 + (1 - a 1)^2 := by
  have h := (component_squares hd hs).sum_le_tsum {1} (fun _ _ => sq_nonneg _)
  rw [sum_singleton] at h
  obtain ⟨p,hp,_,_,ht,he⟩ := residual_moments hd hs
  have hu := squares_le_mass hp ht
  rw [he] at hu
  exact ⟨h,by linarith only [hu]⟩

theorem one_iff (hd : ∀ z, HasDensity (Component z) (a z)) (hs : HasSum a 1) :
    (∑' m, a m ^ 2) = 1 ↔ Conjecture := by
  have ha : HasDensity Reaches (a 1) := by
    rw [show Reaches = Component 1 from funext fun n => propext (least_one n).symm]
    exact hd 1
  have hp := ha.pos convergence_positive_density
  have hu : a 1 ≤ 1 := by
    have h := hs.summable.sum_le_tsum {1} (fun i _ => component_nonneg hd i)
    rwa [sum_singleton,hs.tsum_eq] at h
  obtain ⟨hl,hh⟩ := component_bounds hd hs
  rw [← ha.one_iff]
  constructor
  · intro he
    apply le_antisymm hu
    by_contra! h
    nlinarith only [mul_pos hp (sub_pos.mpr h),he,hh]
  · intro he
    rw [he] at hl hh
    linarith only [hl,hh]

/-- All sequences of deadlines and all subsequences of sample sizes. -/
theorem profile_limit (hf : Allowed f) (hg : Allowed g)
    (hd : ∀ z, HasDensity (Component z) (a z)) (hs : HasSum a 1)
    {X k l : ℕ → ℕ} (hx : Tendsto X atTop atTop) {p q : ℝ}
    (hk : Tendsto (fun i => profile f (X i) (k i)) atTop (𝓝 p))
    (hl : Tendsto (fun i => profile g (X i) (l i)) atTop (𝓝 q)) :
    Tendsto (fun i => probability f g (X i) (k i) (l i)) atTop
      (𝓝 ((∑' m, a m ^ 2)*p*q)) := by
  have ht := (hk.const_mul (∑' m, a m ^ 2)).mul hl
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [hx.eventually (intersection_uniform hf hg hd hs (half_pos he)),
    Metric.tendsto_nhds.mp ht _ (half_pos he)] with i hi ht'
  rw [Real.dist_eq] at ht' ⊢
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add (hi (k i) (l i)) ht').trans_eq (add_halves ε))

theorem profile_late (f : ℕ → ℕ) {X k : ℕ → ℕ} :
    Tendsto (fun i => profile f (X i) (k i)) atTop (𝓝 1) ↔
      Tendsto (fun i => displacement 1 (cost f) (X i) (k i)) atTop atTop := by
  have hg := gaussian_curve (positive_amplitude f).ne'
  constructor
  · intro h
    apply tendsto_atTop.2
    intro T
    have hT : gaussian 1 (cost f) T < 1 :=
      strict_cdf (Real.toNNReal_pos.mpr (variance_pos (positive_amplitude f).ne')).ne' T
    filter_upwards [h.eventually_const_lt hT] with i hi
    exact le_of_not_gt fun he => hi.not_ge (hg.mono he.le)
  · exact fun h => hg.top.comp h

private theorem pin {p q : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1) (hq : ∀ i, q i ∈ Set.Icc (0:ℝ) 1)
    (h : Tendsto (fun i => c*p i*q i) atTop (𝓝 1)) :
    c = 1 ∧ Tendsto p atTop (𝓝 1) ∧ Tendsto q atTop (𝓝 1) := by
  have hup (i : ℕ) : c*p i ≤ c := mul_le_of_le_one_right hc (hp i).2
  have huv (i : ℕ) : c*p i*q i ≤ c*p i :=
    mul_le_of_le_one_right (mul_nonneg hc (hp i).1) (hq i).2
  refine ⟨le_antisymm hc' (le_of_tendsto' h fun i => (huv i).trans (hup i)),?_,?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
      (fun i => (huv i).trans (mul_le_of_le_one_left (hp i).1 hc')) (fun i => (hp i).2)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
      (fun i => mul_le_of_le_one_left (hq i).1 ((hup i).trans hc')) (fun i => (hq i).2)

/-- Asymptotically every ordered pair meets precisely when all starts reach
one and both deadlines lie beyond the Gaussian transition. The sample sizes
need only tend to infinity, and the deadlines may depend on the index. -/
theorem sequence_iff (hf : Allowed f) (hg : Allowed g)
    {X : ℕ → ℕ} (hx : Tendsto X atTop atTop) (k l : ℕ → ℕ) :
    Tendsto (fun i => probability f g (X i) (k i) (l i)) atTop (𝓝 1) ↔
      Conjecture ∧ Tendsto (fun i => displacement 1 (cost f) (X i) (k i)) atTop atTop ∧
        Tendsto (fun i => displacement 1 (cost g) (X i) (l i)) atTop atTop := by
  obtain ⟨a,hs,_,hd,_⟩ := component_law
  rw [← profile_late, ← profile_late, ← one_iff hd hs]
  constructor
  · intro h
    have hc : (∑' m, a m ^ 2) ≤ 1 := by
      simpa using squares_le_mass (component_nonneg hd) hs
    apply pin (tsum_nonneg fun _ => sq_nonneg _) hc
      (fun i => profile_mem f (X i) (k i)) (fun i => profile_mem g (X i) (l i))
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [hx.eventually (intersection_uniform hf hg hd hs (half_pos he)),
      Metric.tendsto_nhds.mp h _ (half_pos he)] with i hi ht
    have hi' := hi (k i) (l i)
    rw [abs_sub_comm] at hi'
    rw [Real.dist_eq] at ht ⊢
    exact (abs_sub_le _ _ _).trans_lt ((add_lt_add hi' ht).trans_eq (add_halves ε))
  · rintro ⟨ha,hk,hl⟩
    simpa only [ha,mul_one] using profile_limit hf hg hd hs hx hk hl

/-- At the two rounded centers the limiting probability is exactly one
quarter of the probability of belonging to the same component. -/
theorem center_limit (hf : Allowed f) (hg : Allowed g)
    (hd : ∀ z, HasDensity (Component z) (a z)) (hs : HasSum a 1) :
    Tendsto (fun N => probability f g N (rounded 1 (cost f) 0 N) (rounded 1 (cost g) 0 N))
      atTop (𝓝 ((∑' m, a m ^ 2)/4)) := by
  have hc (w : ℕ → ℕ) : Tendsto (fun N => profile w N (rounded 1 (cost w) 0 N))
      atTop (𝓝 (1/2)) := by
    rw [← gaussian_half (positive_amplitude w).ne']
    exact ((gaussian_curve (positive_amplitude w).ne').cont.tendsto 0).comp
      (rounded_cutoff (positive_rate w) 0)
  convert profile_limit hf hg hd hs (X := fun i => i) tendsto_id (hc f) (hc g) using 2
  ring

theorem center_iff (hf : Allowed f) (hg : Allowed g) :
    Tendsto (fun N => probability f g N (rounded 1 (cost f) 0 N) (rounded 1 (cost g) 0 N))
      atTop (𝓝 (1/4)) ↔ Conjecture := by
  obtain ⟨a,hs,_,hd,_⟩ := component_law
  rw [← one_iff hd hs]
  have ht := center_limit hf hg hd hs
  constructor
  · exact fun h => by linarith only [tendsto_nhds_unique ht h]
  · intro h
    rwa [h] at ht

end Collatz.Intersection
