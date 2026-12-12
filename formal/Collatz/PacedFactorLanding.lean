import Collatz.PacedFactor
import Collatz.PacedAdaptive
import Collatz.PacedMoment

/-!
# First landings and label masses from a scheduled slope estimate
-/

namespace Collatz.Barrier.Strong.Factor

open Finset Collatz.Descent Collatz.Mean Collatz.Branch Collatz.Phase Filter Topology
open scoped Classical

private theorem rate_margin : mainCadence.c.price (964589/1000000) < 964590/1000000 := by
  norm_num [Plan.Paced.Budget.price, mainCadence, mainBudget]

theorem uniform_prior (h : UniformRate) (c : ℝ) (hc : 1 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℕ, ∀ X ≥ 2^R, ∀ A : Finset ℕ,
      (((Icc 1 X).filter (BadLanding R A)).card:ℝ) ≤ K * X * c^R *
        ((964589/1000000:ℝ)^R + A.card / (2:ℝ)^R) := by
  simpa only [show mainCadence.c.price (964589/1000000) = 964589/1000000 by
    norm_num [Plan.Paced.Budget.price,mainCadence,mainBudget]] using
    mainCadence.tuned_prior (flexible_of_uniform h) (by norm_num) c hc

theorem paced_landing (h : UniformRate) (c : ℝ) (hc : 1 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℕ, ∀ X ≥ 2^R, ∀ A : Finset ℕ,
      (((Icc 1 X).filter (Rejected R A (56*(X.log2+1)))).card : ℝ) ≤
        K * X * c^R * ((964589/1000000:ℝ)^R + A.card / (2:ℝ)^R) := by
  simpa only [show mainCadence.c.price (964589/1000000) = 964589/1000000 by
    norm_num [Plan.Paced.Budget.price,mainCadence,mainBudget], show mainCadence.C = 56 from rfl] using
    mainCadence.tuned_landing (flexible_of_uniform h) (by norm_num) c hc

theorem mass_powers (h : UniformRate) :
    ∃ a b : ℕ → ℝ, (∀ j, HasDensity (Member j) (a j)) ∧
      (∀ m, HasDensity (Component m) (b m)) ∧ HasSum a (b 1) ∧ HasSum b 1 ∧
      ∀ p : ℝ, 94799/100000 ≤ p → p < 1 →
        Summable (fun j => (a j)^p) ∧ Summable (fun m => (b m)^p) := by
  apply mainCadence.tuned_mass (flexible_of_uniform h) (by norm_num) (by decide) rate_margin (by norm_num)
  rw [show (1:ℝ)-94799/100000=5201/100000 by norm_num]
  exact paced_gain

variable {a : ℕ → ℝ}

private theorem components (h : UniformRate) (hd : ∀ m, HasDensity (Component m) (a m)) :
    Summable fun i => (a i)^(1-(5201/100000:ℝ)) :=
  Plan.component_power_sum_local mainCadence.tuned (mainCadence.tuned_suitable (by norm_num))
    (mainCadence.local_estimate (flexible_of_uniform h)) (mainCadence.tuned_one (flexible_of_uniform h) (by decide))
    rate_margin (by norm_num) (by norm_num) paced_gain hd

theorem flight_control (h : UniformRate) (hd : ∀ m, HasDensity (Component m) (a m))
    (hs : HasSum a 1) {D : ℝ} (ht : Tendsto flightRate atTop (𝓝 D)) :
    1 - totalMass ≤ Plan.Paced.moment (5201/100000) a * (D:ℝ)^(5201/105201:ℝ) := by
  simpa only [show (5201/100000:ℝ)/(1+5201/100000) = 5201/105201 by norm_num] using
    Plan.Paced.flight_control (components h hd) (by norm_num) (by norm_num) hd hs ht

theorem paired_control (h : UniformRate) (hd : ∀ m, HasDensity (Component m) (a m))
    (hs : HasSum a 1) {A B C D S O : ℝ} (hb : PeriodBounds A B C D S O)
    {G : ℝ} (ht : Tendsto pairedGap atTop (𝓝 G)) :
    1 - a 1 ≤ Plan.Paced.moment (5201/100000) a * (S*O/(S*O-6) * G)^(5201/105201:ℝ) := by
  simpa only [show (5201/100000:ℝ)/(1+5201/100000) = 5201/105201 by norm_num] using
    Plan.Paced.paired_control (components h hd) (by norm_num) (by norm_num) hd hs hb ht

end Collatz.Barrier.Strong.Factor
