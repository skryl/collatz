import Collatz.StrongPassHit
import Collatz.BarrierPlanMass

/-!
# The improved first-landing estimate at limiting densities

The tail includes all branches absent at the low states. It imposes
no cutoff on the peak of a trajectory starting from a low state.
-/

namespace Collatz.Barrier.Strong

open Finset Filter Topology Collatz.Mean Collatz.Branch
open scoped Classical

theorem limiting_landing (h : Rate) (c : ℝ) (hc : 1 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℕ, ∀ A : Finset ℕ, ∀ h : ℝ,
    HasDensity (BadLanding R A) h →
      h ≤ K * c^R * ((9657251/10000000:ℝ)^R + A.card / (2:ℝ)^R) :=
  Plan.limiting_landing schedule suitable h c hc

theorem forward (h : Rate) (c : ℝ) (hc : 1 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℕ, ∀ X ≥ 2^R, ∀ P : ℕ → Prop,
      (∀ n, P n → P (shortcut n)) → (count P X : ℝ) ≤
        K * X * c^R * ((9657251/10000000:ℝ)^R + count P (2^R) / (2:ℝ)^R) :=
  Plan.forward schedule suitable h c hc

theorem powers_bound (R : ℕ) (hR : 1 ≤ R) :
    ((powers R).card:ℝ) / 2^R ≤ 2*(9657251/10000000:ℝ)^R :=
  Plan.powers_bound schedule suitable R hR

theorem mass_tail (h : Rate) (r : ℝ) (hr : 9657251/10000000 < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ R ≥ 8, ∀ a : ℕ → ℝ, ∀ b : ℝ,
      (∀ j, HasDensity (Member j) (a j)) → HasDensity Reaches b →
      b - (∑ j ∈ tags (2^R), a j) ∈ Set.Icc (0:ℝ) (K*r^R) :=
  Plan.mass_tail schedule suitable h r hr

theorem component_tail (h : Rate) (r : ℝ) (hr : 9657251/10000000 < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ R ≥ 8, ∀ a : ℕ → ℝ,
    (∀ m, HasDensity (Component m) (a m)) →
    1 - (∑ m ∈ range (2^R+1), a m) ∈ Set.Icc (0:ℝ) (K*r^R) :=
  Plan.component_tail schedule suitable h r hr

end Collatz.Barrier.Strong
