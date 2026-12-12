import Collatz.PhaseFlight
import Collatz.PhaseJointGap
import Mathlib.Analysis.MeanInequalities

/-!
# Interpolation with any component-mass moment below order one

The same moment controls every selection of components, independently
of the statistic used to measure the squared mass.
-/

namespace Collatz.Barrier.Plan.Paced

open Finset Filter Topology Collatz.Mean Collatz.Branch Collatz.Phase
open scoped Classical

noncomputable def moment (d : ℝ) (a : ℕ → ℝ) : ℝ :=
  (∑' i, (a i)^(1-d)) ^ (1/(1+d))

theorem interpolate {d : ℝ} (hd : 0 < d) (hd' : d < 1)
    {a p : ℕ → ℝ} {u : ℝ} (hp : HasSum p u)
    (hl : ∀ i, 0 ≤ p i) (hu : ∀ i, p i ≤ a i)
    (ha : Summable fun i => (a i)^(1-d)) :
    u ≤ moment d a * (∑' i, p i^2)^(d/(1+d)) := by
  let f (i : ℕ) := (p i)^((1-d)/(1+d))
  let g (i : ℕ) := (p i)^(2*d/(1+d))
  let P : ℝ := 1+d
  let Q : ℝ := (1+d)/d
  have hd₀ := sub_pos.mpr hd'
  have hd₁ : 0 < 1 + d := by positivity
  have hcon : P.HolderConjugate Q := by
    rw [Real.holderConjugate_iff]
    unfold P Q
    constructor
    · linarith
    field_simp
  have hf (i : ℕ) : 0 ≤ f i := Real.rpow_nonneg (hl i) _
  have hg (i : ℕ) : 0 ≤ g i := Real.rpow_nonneg (hl i) _
  have hf' (i : ℕ) : (f i)^P ≤ (a i)^(1-d) := by
    unfold f P
    rw [← Real.rpow_mul (hl i),div_mul_cancel₀ _ hd₁.ne']
    exact Real.rpow_le_rpow (hl i) (hu i) hd₀.le
  have hg' : (fun i => (g i)^Q) = (fun i => p i^2) := by
    funext i
    unfold g Q
    rw [← Real.rpow_mul (hl i),show 2*d/(1+d)*((1+d)/d) = 2 by field_simp,Real.rpow_two]
  have hf'' : Summable (fun i => (f i)^P) :=
    Summable.of_nonneg_of_le (fun i => Real.rpow_nonneg (hf i) _) hf' ha
  have hg'' : Summable (fun i => (g i)^Q) := by
    rw [hg']
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) ?_ (hp.mul_right u).summable
    intro i
    have hx := hp.summable.sum_le_tsum {i} (fun j _ => hl j)
    rw [sum_singleton,hp.tsum_eq] at hx
    rw [sq]
    exact mul_le_mul_of_nonneg_left hx (hl i)
  have he := Real.inner_le_Lp_mul_Lq_tsum_of_nonneg hcon hf hg hf'' hg''
  have hh : (fun i => f i * g i) = p := by
    funext i
    unfold f g
    rw [← Real.rpow_add_of_nonneg (hl i) (by positivity) (by positivity),
      show (1-d)/(1+d)+2*d/(1+d)=1 by field_simp; ring, Real.rpow_one]
  rw [hh,hp.tsum_eq,hg',show 1/Q = d/(1+d) by unfold Q; field_simp] at he
  apply he.trans
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow
    (tsum_nonneg fun i => Real.rpow_nonneg (hf i) _) (hf''.tsum_le_tsum hf' ha)
    (by unfold P; positivity)) (by positivity)

variable {a : ℕ → ℝ} {d : ℝ}

theorem flight_control (h : Summable fun i => (a i)^(1-d)) (hd₀ : 0 < d) (hd₁ : d < 1)
    (hd : ∀ m, HasDensity (Component m) (a m))
    (hs : HasSum a 1) {D : ℝ} (ht : Tendsto flightRate atTop (𝓝 D)) :
    1 - totalMass ≤ moment d a * (D:ℝ)^(d/(1+d)) := by
  obtain rfl := tendsto_nhds_unique ht (flight_limit hd hs)
  have hl (m : ℕ) : 0 ≤ flightWeights a m := by
    unfold flightWeights
    split <;> first | exact le_rfl | exact component_nonneg hd m
  have hu (m : ℕ) : flightWeights a m ≤ a m := by
    unfold flightWeights
    split <;> first | exact le_rfl | exact component_nonneg hd m
  exact interpolate hd₀ hd₁ (flight_sum hd) hl hu h

theorem paired_control (h : Summable fun i => (a i)^(1-d)) (hd₀ : 0 < d) (hd₁ : d < 1)
    (hd : ∀ m, HasDensity (Component m) (a m))
    (hs : HasSum a 1) {A B C D S O : ℝ} (hb : PeriodBounds A B C D S O)
    {G : ℝ} (ht : Tendsto pairedGap atTop (𝓝 G)) :
    1 - a 1 ≤ moment d a * (S*O/(S*O-6) * G)^(d/(1+d)) := by
  obtain rfl := tendsto_nhds_unique ht (paired_gap_limit hd hs)
  obtain ⟨p,hl,hu,_,hp,hq⟩ := residual_moments hd hs
  obtain ⟨_,_,he⟩ := hb.paired_gap_estimate hd hs
  have hm : 0 ≤ moment d a := Real.rpow_nonneg
    (tsum_nonneg fun i => Real.rpow_nonneg (component_nonneg hd i) _) _
  apply (interpolate hd₀ hd₁ hp hl hu h).trans
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (tsum_nonneg fun _ => sq_nonneg _) (hq.trans_le he) (by positivity)) hm

end Collatz.Barrier.Plan.Paced
