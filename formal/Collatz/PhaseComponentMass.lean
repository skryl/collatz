import Collatz.PhaseEscape
import Collatz.PhaseMeet

/-!
# Controlling the collision coefficient by component masses

Within each component the total point mass is bounded by its density.
A single periodic atom has at most half that density, and at most a third
outside the component of one. This converts a collision estimate into an
estimate on the sum of squares of densities of exceptional components.
-/

namespace Collatz.Phase

open Finset Filter Topology Function Mean Clock Branch

variable {a : ℕ → ℝ}

theorem component_nonneg (hd : ∀ m, HasDensity (Component m) (a m)) (m : ℕ) :
    0 ≤ a m :=
  ge_of_tendsto (hd m) (Eventually.of_forall fun _ => by positivity)

private theorem least_iterated (k x : ℕ) : least (shortcut^[k] x) = least x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply',least_shortcut,ih]

theorem component_finite (hd : ∀ m, HasDensity (Component m) (a m)) (m : ℕ)
    (S : Finset ℕ) (hS : ∀ y ∈ S, least y = m) : ∑ y ∈ S, mass y ≤ a m := by
  have hl := default_profile.finite S
  rw [mul_one] at hl
  apply le_of_tendsto_of_tendsto hl (hd m) (Eventually.of_forall ?_)
  intro N
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (count_mono ?_)) (Nat.cast_nonneg _)
  intro x _ _ hx
  exact (least_iterated _ _).symm.trans (hS _ hx)

theorem component_atom (hd : ∀ m, HasDensity (Component m) (a m))
    {m y : ℕ} (he : least y = m) :
    mass y ≤ a m / (if m = 1 then 2 else 3) := by
  have hl := component_nonneg hd m
  have hz : 0 ≤ a m / (if m = 1 then 2 else 3) :=
    div_nonneg hl (by split <;> norm_num)
  by_cases hy : 0 < y
  · by_cases ha : y ∈ periodicPts shortcut
    · have hd' := Cycle.minimal ha
      have hs := (shortcut_targets hy).choose_spec.2.1
      have hb : (shortcut_targets hy).choose ≤ a m := by
        apply Branch.density_mono hs (hd m)
        rintro x _ ⟨k,hk⟩
        exact (least_iterated k x).symm.trans ((congrArg least hk).trans he)
      rw [mass,dite_eq_left hy]
      apply div_le_div₀ hl hb (by split <;> norm_num)
      split
      · have h₂ : 2 ≤ minimalPeriod shortcut y := by
          have hp := hd'.pos
          by_contra! h
          have hh : shortcut^[minimalPeriod shortcut y] y = y := hd'.lap
          rw [show minimalPeriod shortcut y = 1 by omega] at hh
          change shortcut y = y at hh
          unfold shortcut at hh
          split at hh <;> omega
        exact_mod_cast h₂
      · rename_i hm
        have hy' : 2 < y := by
          by_contra! h
          have h₁ : least 1 = 1 := (least_one _).mpr reaches_one
          have h₂ : least 2 = 1 := (least_shortcut 2).symm.trans h₁
          interval_cases y <;> omega
        exact_mod_cast other_period hy' hd'
    rw [mass_eq_zero ha]
    exact hz
  simpa only [mass,dite_eq_right hy] using hz

private theorem fiber_squares (hd : ∀ m, HasDensity (Component m) (a m))
    (m : ℕ) (S : Finset ℕ) (hS : ∀ y ∈ S, least y = m) :
    ∑ y ∈ S, mass y ^ 2 ≤ a m ^ 2/3 + if m = 1 then a 1 ^ 2/6 else 0 := by
  have hl := component_nonneg hd m
  calc
    _ ≤ ∑ y ∈ S, mass y * (a m / (if m = 1 then 2 else 3)) := by
      refine sum_le_sum fun y hy => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_left (component_atom hd (hS y hy)) (mass_nonneg _)
    _ ≤ a m * (a m / (if m = 1 then 2 else 3)) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (component_finite hd m S hS)
        (div_nonneg hl (by split <;> norm_num))
    _ = _ := by split <;> first | subst m; ring | ring

theorem coefficient_components (hd : ∀ m, HasDensity (Component m) (a m)) (hs : HasSum a 1) :
    coefficient ≤ (∑' m, a m ^ 2)/3 + a 1 ^ 2/6 := by
  apply le_of_tendsto mass_square_summable.hasSum.tendsto_sum_nat
  apply Eventually.of_forall
  intro n
  let S := insert 1 ((range n).image least)
  have h : ∀ i ∈ range n, least i ∈ S :=
    fun _ hi => mem_insert_of_mem (mem_image_of_mem _ hi)
  rw [← sum_fiberwise_of_maps_to h (fun y => mass y ^ 2)]
  refine le_trans (sum_le_sum (s := S) (fun m _ =>
    fiber_squares hd m _ (fun _ hy => (mem_filter.mp hy).2))) ?_
  rw [sum_add_distrib,← sum_div,sum_ite_eq',ite_eq_left (show 1 ∈ S by simp [S])]
  exact add_le_add_left (div_le_div_of_nonneg_right
    ((component_squares hd hs).sum_le_tsum S (fun _ _ => sq_nonneg _)) (by norm_num)) _

end Collatz.Phase
