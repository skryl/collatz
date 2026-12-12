import Collatz.FactorTightLanding

/-!
# The improved first-landing estimate at limiting densities

The tail includes all branches absent at the low states. It imposes
no cutoff on the peak of a trajectory starting from a low state.
-/

namespace Collatz.Barrier.Strong.Factor.Tight

open Finset Filter Topology Collatz.Mean Collatz.Branch
open scoped Classical

private theorem base_eq : mainCadence.tuned.localBase = 964407/1000000 := by
  change mainCadence.c.price _ = _
  norm_num [mainCadence, mainBudget, Plan.Paced.Budget.price]

private theorem twice_eq :
    (1928814/1000000:ℝ) = 2 * mainCadence.tuned.localBase := by
  rw [base_eq]
  norm_num

private theorem suitable : Plan.Suitable mainCadence.tuned :=
  mainCadence.tuned_suitable (by norm_num)

private theorem local_count : Plan.Paced.Local mainCadence.tuned :=
  mainCadence.local_estimate flexible

private theorem single_drop : Plan.OneRate mainCadence.tuned :=
  mainCadence.tuned_one flexible (by decide)

theorem limiting_landing (c : ℝ) (hc : 1 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℕ, ∀ A : Finset ℕ, ∀ h : ℝ,
    HasDensity (BadLanding R A) h →
      h ≤ K * c^R * ((964407/1000000:ℝ)^R + A.card / (2:ℝ)^R) := by
  simpa only [base_eq] using Plan.limiting_landing_local mainCadence.tuned suitable local_count c hc

theorem forward (c : ℝ) (hc : 1 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℕ, ∀ X ≥ 2^R, ∀ P : ℕ → Prop,
      (∀ n, P n → P (shortcut n)) → (count P X : ℝ) ≤
        K * X * c^R * ((964407/1000000:ℝ)^R + count P (2^R) / (2:ℝ)^R) := by
  simpa only [base_eq] using Plan.forward_local mainCadence.tuned suitable local_count c hc

theorem powers_bound (R : ℕ) (hR : 1 ≤ R) :
    ((Branch.powers R).card:ℝ) / 2^R ≤ 2*(964407/1000000:ℝ)^R :=
  by simpa only [base_eq] using Plan.powers_bound mainCadence.tuned suitable R hR

theorem mass_tail (r : ℝ) (hr : 964407/1000000 < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ R ≥ 8, ∀ a : ℕ → ℝ, ∀ b : ℝ,
      (∀ j, HasDensity (Member j) (a j)) → HasDensity Reaches b →
      b - (∑ j ∈ tags (2^R), a j) ∈ Set.Icc (0:ℝ) (K*r^R) :=
  Plan.mass_tail_local mainCadence.tuned suitable local_count r (base_eq.trans_lt hr)

theorem component_tail (r : ℝ) (hr : 964407/1000000 < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ R ≥ 8, ∀ a : ℕ → ℝ,
    (∀ m, HasDensity (Component m) (a m)) →
    1 - (∑ m ∈ range (2^R+1), a m) ∈ Set.Icc (0:ℝ) (K*r^R) :=
  Plan.component_tail_local mainCadence.tuned suitable local_count r (base_eq.trans_lt hr)


theorem labels_card :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, ∀ f : ℕ → ℕ, Persistent f →
      (((Icc 1 (2^q)).image f).card:ℝ) ≤ C * (1928814/1000000:ℝ)^q := by
  rw [twice_eq]
  exact Plan.labels_card_local mainCadence.tuned suitable single_drop

theorem tags_card :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ,
      ((tags (2^q)).card:ℝ) ≤ C * (1928814/1000000:ℝ)^q := by
  rw [twice_eq]
  exact Plan.tags_card_local mainCadence.tuned suitable single_drop

end Collatz.Barrier.Strong.Factor.Tight
