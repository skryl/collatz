import Collatz.PacedYPowers
import Collatz.PacedMoment

/-!
# Turning a collision coefficient into a bound on escaping mass

The same moment controls every selection of components. Thus the
constant can be fixed before choosing both the weights and the statistic.
-/

namespace Collatz.Barrier.Strong.Y

open Finset Filter Topology Collatz.Mean Collatz.Branch Collatz.Phase
open scoped Classical

noncomputable def moment (a : ℕ → ℝ) : ℝ :=
  (∑' i, (a i)^(23729/25000:ℝ)) ^ (25000/26271:ℝ)

theorem interpolate {a p : ℕ → ℝ} {u : ℝ} (hp : HasSum p u)
    (hl : ∀ i, 0 ≤ p i) (hu : ∀ i, p i ≤ a i)
    (ha : Summable fun i => (a i)^(23729/25000:ℝ)) :
    u ≤ moment a * (∑' i, p i^2)^(1271/26271:ℝ) := by
  have h := Plan.Paced.interpolate (d := 1271/25000) (by norm_num) (by norm_num) hp hl hu
    (by norm_num; exact ha)
  norm_num [Plan.Paced.moment] at h
  exact h

variable {a : ℕ → ℝ}

private theorem power (h : UniformRate) (hd : ∀ m, HasDensity (Component m) (a m)) :
    Summable fun i => (a i)^(1-(1271/25000:ℝ)) := by
  norm_num
  exact component_power_sum h hd

theorem flight_control (h : UniformRate) (hd : ∀ m, HasDensity (Component m) (a m))
    (hs : HasSum a 1) {D : ℝ} (ht : Tendsto flightRate atTop (𝓝 D)) :
    1 - totalMass ≤ moment a * (D:ℝ)^(1271/26271:ℝ) := by
  have h' := Plan.Paced.flight_control (power h hd) (by norm_num) (by norm_num) hd hs ht
  norm_num [Plan.Paced.moment,moment] at h' ⊢
  exact h'

theorem paired_control (h : UniformRate) (hd : ∀ m, HasDensity (Component m) (a m))
    (hs : HasSum a 1) {A B C D S O : ℝ} (hb : PeriodBounds A B C D S O)
    {G : ℝ} (ht : Tendsto pairedGap atTop (𝓝 G)) :
    1 - a 1 ≤ moment a * (S*O/(S*O-6) * G)^(1271/26271:ℝ) := by
  have h' := Plan.Paced.paired_control (power h hd) (by norm_num) (by norm_num) hd hs hb ht
  norm_num [Plan.Paced.moment,moment] at h' ⊢
  exact h'

end Collatz.Barrier.Strong.Y
