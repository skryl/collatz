import Collatz.SixClock
import Collatz.PacedAdaptive
import Collatz.PacedMoment

/-!
# First landings and label masses from a scheduled slope estimate
-/

namespace Collatz.Barrier.Strong.Factor.Six.Tight

open Finset Collatz.Descent Collatz.Mean Collatz.Branch Collatz.Phase Filter Topology
open scoped Classical

private theorem rate_margin : mainCadence.c.price (9637219/10000000) < 963722/1000000 := by
  norm_num [Plan.Paced.Budget.price, mainCadence, mainBudget]

theorem uniform_prior (c : ℝ) (hc : 1 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℕ, ∀ X ≥ 2^R, ∀ A : Finset ℕ,
      (((Icc 1 X).filter (BadLanding R A)).card:ℝ) ≤ K * X * c^R *
        ((9637219/10000000:ℝ)^R + A.card / (2:ℝ)^R) := by
  simpa only [show mainCadence.c.price (9637219/10000000) = 9637219/10000000 by
    norm_num [Plan.Paced.Budget.price,mainCadence,mainBudget]] using
    mainCadence.tuned_prior flexible (by norm_num) c hc

theorem landing (c : ℝ) (hc : 1 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℕ, ∀ X ≥ 2^R, ∀ A : Finset ℕ,
      (((Icc 1 X).filter (Rejected R A (119*(X.log2+1)))).card : ℝ) ≤
        K * X * c^R * ((9637219/10000000:ℝ)^R + A.card / (2:ℝ)^R) := by
  simpa only [show mainCadence.c.price (9637219/10000000) = 9637219/10000000 by
    norm_num [Plan.Paced.Budget.price,mainCadence,mainBudget], show mainCadence.C = 119 from rfl] using
    mainCadence.tuned_landing flexible (by norm_num) c hc

theorem powers :
    ∃ a b : ℕ → ℝ, (∀ j, HasDensity (Member j) (a j)) ∧
      (∀ m, HasDensity (Component m) (b m)) ∧ HasSum a (b 1) ∧ HasSum b 1 ∧
      ∀ p : ℝ, 94669/100000 ≤ p → p < 1 →
        Summable (fun j => (a j)^p) ∧ Summable (fun m => (b m)^p) := by
  apply mainCadence.tuned_mass flexible (by norm_num) (by decide) rate_margin (by norm_num)
  rw [show (1:ℝ)-94669/100000=5331/100000 by norm_num]
  exact paced_gain

variable {a : ℕ → ℝ}

private theorem components (hd : ∀ m, HasDensity (Component m) (a m)) :
    Summable fun i => (a i)^(1-(5331/100000:ℝ)) :=
  Plan.component_power_sum_local mainCadence.tuned (mainCadence.tuned_suitable (by norm_num))
    (mainCadence.local_estimate flexible) (mainCadence.tuned_one flexible (by decide))
    rate_margin (by norm_num) (by norm_num) paced_gain hd

theorem flight_control (hd : ∀ m, HasDensity (Component m) (a m))
    (hs : HasSum a 1) {D : ℝ} (ht : Tendsto flightRate atTop (𝓝 D)) :
    1 - totalMass ≤ Plan.Paced.moment (5331/100000) a * (D:ℝ)^(5331/105331:ℝ) := by
  simpa only [show (5331/100000:ℝ)/(1+5331/100000) = 5331/105331 by norm_num] using
    Plan.Paced.flight_control (components hd) (by norm_num) (by norm_num) hd hs ht

theorem paired_control (hd : ∀ m, HasDensity (Component m) (a m))
    (hs : HasSum a 1) {A B C D S O : ℝ} (hb : PeriodBounds A B C D S O)
    {G : ℝ} (ht : Tendsto pairedGap atTop (𝓝 G)) :
    1 - a 1 ≤ Plan.Paced.moment (5331/100000) a * (S*O/(S*O-6) * G)^(5331/105331:ℝ) := by
  simpa only [show (5331/100000:ℝ)/(1+5331/100000) = 5331/105331 by norm_num] using
    Plan.Paced.paired_control (components hd) (by norm_num) (by norm_num) hd hs hb ht

end Collatz.Barrier.Strong.Factor.Six.Tight
