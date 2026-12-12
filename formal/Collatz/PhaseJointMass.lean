import Collatz.PhaseSeparation
import Mathlib.Data.Nat.Pairing

/-!
# The atom for observing a pair of states on a single input

The first coordinate is the shortcut observation and the second
is the ordinary one. We pair the two natural numbers so that the
one-coordinate comparison of frequencies applies unchanged.
-/

namespace Collatz.Phase

open Finset Filter Function Topology Mean Clock Branch
open scoped Classical

def paired (k l n : ℕ) : ℕ := Nat.pair (shortcut^[k] n) (collatz^[l] n)

noncomputable def pairMass (w : ℕ) : ℝ :=
  let y := (Nat.unpair w).1
  let z := (Nat.unpair w).2
  if z ∈ periodicPts collatz ∧ least y = least z then
    mass y / minimalPeriod collatz y else 0

noncomputable def pairCoefficient : ℝ := ∑' w, pairMass w ^ 2

theorem pair_frequency (k l N y z : ℕ) :
    frequency (paired k l) N (Nat.pair y z) =
      (count (fun n => shortcut^[k] n = y ∧ collatz^[l] n = z) N : ℝ)/N := by
  simp only [frequency,paired,Nat.pair_eq_pair]

theorem pair_mass (y z : ℕ) :
    pairMass (Nat.pair y z) = if z ∈ periodicPts collatz ∧ least y = least z then
      mass y / minimalPeriod collatz y else 0 := by
  simp [pairMass]

theorem pair_nonneg (w : ℕ) : 0 ≤ pairMass w := by
  unfold pairMass
  dsimp only
  split
  · exact div_nonneg (mass_nonneg _) (Nat.cast_nonneg _)
  exact le_rfl

theorem marked_periodic {n : ℕ} (hn : 0 < n) (hp : n ∈ periodicPts shortcut) :
    ∃ y : ℕ, 0 < y ∧ y%6 ≠ 4 ∧ y ∈ periodicPts shortcut ∧ least n = least y := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases he : n%2 = 0
    · have hd := minimalPeriod_pos_of_mem_periodicPts hp
      have ha : shortcut n ∈ periodicPts shortcut :=
        mk_mem_periodicPts hd (isPeriodicPt_minimalPeriod shortcut n).apply
      have ht : shortcut n = n/2 := by simp [shortcut,he]
      obtain ⟨y,hy,hz,hu,hl⟩ := ih (shortcut n) (by omega) (by omega) ha
      exact ⟨y,hy,hz,hu,(least_shortcut _).symm.trans hl⟩
    exact ⟨n,hn,by omega,hp,rfl⟩

theorem pair_atom {y z : ℕ} (hy : 0 < y) (hp : y ∈ periodicPts shortcut)
    (hz : z ∈ periodicPts collatz) (hm : least y = least z) :
    ∃ t : ℕ, 0 < t ∧ t%6 ≠ 4 ∧ t ∈ periodicPts shortcut ∧ t ∈ periodicPts collatz ∧
    ∃ i j : ℕ, shortcut^[i] t = y ∧ collatz^[j] t = z ∧
      pairMass (Nat.pair y z) =
        (target_density t).choose / (minimalPeriod shortcut t * (minimalPeriod collatz t : ℝ)) := by
  obtain ⟨t,ht,hn,hq,he⟩ := marked_periodic hy hp
  have ho := shortcut_periodic ht hq
  obtain ⟨i,hi⟩ := (shortcut_basin hp _).mpr he.symm
  obtain ⟨j,hj⟩ := (ordinary_basin hz _).mpr (he.symm.trans hm)
  obtain ⟨k,hk⟩ := (ordinary_basin (shortcut_periodic hy hp) _).mpr he.symm
  obtain ⟨a,_,_,hd,_⟩ := component_law
  have ha := hd (least t)
  rw [← show ReachesTarget t = Component (least t) from funext fun n =>
    propext (ordinary_basin ho n)] at ha
  refine ⟨t,ht,hn,hq,ho,i,j,hi,hj,?_⟩
  rw [pair_mass,ite_eq_left ⟨hz,hm⟩, shortcut_atom_formula hd hy hp,he,
    tendsto_nhds_unique (target_density t).choose_spec.2 ha]
  rw [← hi, minimalPeriod_apply_iterate hq i, hi, ← hk,minimalPeriod_apply_iterate ho k]
  ring

theorem mass_ordinary_nonperiodic {y : ℕ} (hy : y ∉ periodicPts collatz) : mass y = 0 := by
  by_cases ht : 0 < y
  · exact mass_eq_zero (fun hp => hy (shortcut_periodic ht hp))
  simp [mass,ht]

theorem pair_row (y : ℕ) (F : ℝ → ℝ) (hz : F 0 = 0) :
    HasSum (fun z => F (pairMass (Nat.pair y z)))
      (minimalPeriod collatz y * F (mass y / minimalPeriod collatz y)) := by
  by_cases hp : y ∈ periodicPts collatz
  · let d := minimalPeriod collatz y
    let b := fun j : ℕ => collatz^[j] y
    let S := (range d).image b
    have hd : 0 < d := minimalPeriod_pos_of_mem_periodicPts hp
    have hc : S.card = d := by
      have hi : Set.InjOn b (range d : Set ℕ) :=
        fun _ h _ h' he => (Cycle.minimal hp).distinct (mem_range.mp h) (mem_range.mp h') he
      exact (card_image_of_injOn hi).trans (card_range d)
    have h₁ (z : ℕ) (h : z ∉ S) : F (pairMass (Nat.pair y z)) = 0 := by
      have hx : ¬(z ∈ periodicPts collatz ∧ least y = least z) := by
        rintro ⟨ht,he⟩
        obtain ⟨j,hj⟩ := (ordinary_basin ht y).mpr he
        exact h (mem_image.mpr ⟨j%d,mem_range.mpr (Nat.mod_lt j hd),
          ((isPeriodicPt_minimalPeriod collatz y).iterate_mod_apply j).trans hj⟩)
      rw [pair_mass,ite_eq_right hx,hz]
    have h₂ (z : ℕ) (h : z ∈ S) : F (pairMass (Nat.pair y z)) = F (mass y / d) := by
      obtain ⟨j,_,rfl⟩ := mem_image.mp h
      have ht : b j ∈ periodicPts collatz :=
        mk_mem_periodicPts hd ((isPeriodicPt_minimalPeriod collatz y).apply_iterate j)
      rw [pair_mass,ite_eq_left ⟨ht,(least_iter y j).symm⟩]
    have h := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ) h₁
    rw [sum_congr rfl h₂,sum_const,hc,nsmul_eq_mul] at h
    exact h
  simp [pair_mass,mass_ordinary_nonperiodic hp,hz]

theorem pair_row_sum (y : ℕ) :
    HasSum (fun z => pairMass (Nat.pair y z)) (mass y) := by
  have h := pair_row y id rfl
  simp only [id_eq] at h
  by_cases hy : y ∈ periodicPts collatz
  · rw [mul_div_cancel₀ _
      (Nat.cast_pos.mpr (minimalPeriod_pos_of_mem_periodicPts hy)).ne'] at h
    exact h
  simpa [mass_ordinary_nonperiodic hy] using h

theorem pair_mass_sum : HasSum pairMass totalMass := by
  let g := pairMass ∘ Nat.pairEquiv
  have hs : Summable g := by
    apply (summable_prod_of_nonneg (show 0 ≤ g from fun x => pair_nonneg _)).mpr
    refine ⟨fun y => (pair_row_sum y).summable,?_⟩
    exact mass_summable.congr (fun y => (pair_row_sum y).tsum_eq.symm)
  apply Nat.pairEquiv.hasSum_iff.mp
  change HasSum g totalMass
  rw [hs.hasSum_iff,hs.tsum_prod]
  exact tsum_congr fun y => (pair_row_sum y).tsum_eq

theorem pair_finite (s : Finset ℕ) : ∑ w ∈ s, pairMass w ≤ 1 :=
  (pair_mass_sum.summable.sum_le_tsum s (fun w _ => pair_nonneg w)).trans
    (pair_mass_sum.tsum_eq.trans_le total_le_one)

theorem pair_squares : HasSum (fun w => pairMass w ^ 2) pairCoefficient := by
  apply Summable.hasSum
  apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ pair_mass_sum.summable
  intro w
  rw [sq]
  exact mul_le_of_le_one_right (pair_nonneg w) (by simpa using pair_finite {w})

theorem pair_coefficient_formula :
    HasSum (fun y => mass y ^ 2 / minimalPeriod collatz y) pairCoefficient := by
  have hs := Nat.pairEquiv.hasSum_iff.mpr pair_squares
  apply hs.prod_fiberwise
  intro y
  have h := pair_row y (fun x => x^2) (by norm_num)
  by_cases hy : y ∈ periodicPts collatz
  · have hp : 0 < (minimalPeriod collatz y : ℝ) := Nat.cast_pos.mpr
      (minimalPeriod_pos_of_mem_periodicPts hy)
    rw [show (minimalPeriod collatz y:ℝ) * (mass y / minimalPeriod collatz y)^2 =
      mass y ^ 2 / minimalPeriod collatz y by field_simp] at h
    exact h
  rw [minimalPeriod_eq_zero_of_notMem_periodicPts hy,Nat.cast_zero,div_zero]
  simpa [mass_ordinary_nonperiodic hy] using h

end Collatz.Phase
