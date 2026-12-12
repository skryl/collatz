import Collatz.StrongTransferPowers
import Collatz.PhaseFlight
import Collatz.PhaseJointGap
import Mathlib.Analysis.MeanInequalities

/-!
# Turning a collision coefficient into a bound on escaping mass

The same moment controls every selection of components. Thus the
constant can be fixed before choosing both the weights and the statistic.
-/

namespace Collatz.Barrier.Strong

open Finset Filter Topology Collatz.Mean Collatz.Branch Collatz.Phase
open scoped Classical

noncomputable def moment (a : ℕ → ℝ) : ℝ :=
  (∑' i, (a i)^(9496845/10000000:ℝ)) ^ (10000000/10503155:ℝ)

theorem interpolate {a p : ℕ → ℝ} {u : ℝ} (hp : HasSum p u)
    (hl : ∀ i, 0 ≤ p i) (hu : ∀ i, p i ≤ a i)
    (ha : Summable fun i => (a i)^(9496845/10000000:ℝ)) :
    u ≤ moment a * (∑' i, p i^2)^(503155/10503155:ℝ) := by
  let f (i : ℕ) := (p i)^(9496845/10503155:ℝ)
  let g (i : ℕ) := (p i)^(1006310/10503155:ℝ)
  let P : ℝ := 10503155/10000000
  let Q : ℝ := 10503155/503155
  have hcon : P.HolderConjugate Q := by
    rw [Real.holderConjugate_iff]
    unfold P Q
    norm_num
  have hf (i : ℕ) : 0 ≤ f i := Real.rpow_nonneg (hl i) _
  have hg (i : ℕ) : 0 ≤ g i := Real.rpow_nonneg (hl i) _
  have hf' (i : ℕ) : (f i)^P ≤ (a i)^(9496845/10000000:ℝ) := by
    unfold f P
    rw [← Real.rpow_mul (hl i),show (9496845/10503155:ℝ)*(10503155/10000000) =
      9496845/10000000 by norm_num]
    exact Real.rpow_le_rpow (hl i) (hu i) (by norm_num)
  have hg' : (fun i => (g i)^Q) = (fun i => p i^2) := by
    funext i
    unfold g Q
    rw [← Real.rpow_mul (hl i),show (1006310/10503155:ℝ)*(10503155/503155) =
      2 by norm_num,Real.rpow_two]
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
    rw [← Real.rpow_add_of_nonneg (hl i) (by norm_num) (by norm_num),
      show (9496845/10503155:ℝ)+1006310/10503155=1 by norm_num,Real.rpow_one]
  rw [hh,hp.tsum_eq,hg',show 1/P = 10000000/10503155 by unfold P; norm_num,
    show 1/Q = 503155/10503155 by unfold Q; norm_num] at he
  apply he.trans
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow
    (tsum_nonneg fun i => Real.rpow_nonneg (hf i) _) (hf''.tsum_le_tsum hf' ha)
    (by norm_num)) (by positivity)

variable {a : ℕ → ℝ}

theorem flight_control (h : Rate) (hd : ∀ m, HasDensity (Component m) (a m))
    (hs : HasSum a 1) {D : ℝ} (ht : Tendsto flightRate atTop (𝓝 D)) :
    1 - totalMass ≤ moment a * (D:ℝ)^(503155/10503155:ℝ) := by
  obtain rfl := tendsto_nhds_unique ht (flight_limit hd hs)
  have hl (m : ℕ) : 0 ≤ flightWeights a m := by
    unfold flightWeights
    split <;> first | exact le_rfl | exact component_nonneg hd m
  have hu (m : ℕ) : flightWeights a m ≤ a m := by
    unfold flightWeights
    split <;> first | exact le_rfl | exact component_nonneg hd m
  exact interpolate (flight_sum hd) hl hu
    (component_power_sum_of_order h le_rfl (by norm_num) hd)

theorem paired_control (h : Rate) (hd : ∀ m, HasDensity (Component m) (a m))
    (hs : HasSum a 1) {A B C D S O : ℝ} (hb : PeriodBounds A B C D S O)
    {G : ℝ} (ht : Tendsto pairedGap atTop (𝓝 G)) :
    1 - a 1 ≤ moment a * (S*O/(S*O-6) * G)^(503155/10503155:ℝ) := by
  obtain rfl := tendsto_nhds_unique ht (paired_gap_limit hd hs)
  obtain ⟨p,hl,hu,_,hp,hq⟩ := residual_moments hd hs
  obtain ⟨_,_,he⟩ := hb.paired_gap_estimate hd hs
  have hm : 0 ≤ moment a := Real.rpow_nonneg
    (tsum_nonneg fun i => Real.rpow_nonneg (component_nonneg hd i) _) _
  apply (interpolate hp hl hu (component_power_sum_of_order h le_rfl (by norm_num) hd)).trans
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (tsum_nonneg fun _ => sq_nonneg _) (hq.trans_le he) (by norm_num)) hm

end Collatz.Barrier.Strong
