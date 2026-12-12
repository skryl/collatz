import Collatz.SixLanding

/-!
# Truncating terminal masses at a fixed rank
-/

namespace Collatz.Barrier.Strong.Factor.Six.Tight

open Finset Collatz.Mean Collatz.Branch
open scoped Classical

private theorem base_eq : mainCadence.tuned.localBase = 9637219/10000000 := by
  change mainCadence.c.price _ = _
  norm_num [mainCadence, mainBudget, Plan.Paced.Budget.price]

private theorem suitable : Plan.Suitable mainCadence.tuned :=
  mainCadence.tuned_suitable (by norm_num)

theorem mass_tail (r : ℝ) (hr : 9637219/10000000 < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ R ≥ 8, ∀ a : ℕ → ℝ, ∀ b : ℝ,
      (∀ j, HasDensity (Member j) (a j)) → HasDensity Reaches b →
      b - (∑ j ∈ tags (2^R), a j) ∈ Set.Icc (0:ℝ) (K*r^R) :=
  Plan.mass_tail_local mainCadence.tuned suitable (mainCadence.local_estimate flexible) r
    (base_eq.trans_lt hr)

theorem component_tail (r : ℝ) (hr : 9637219/10000000 < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ R ≥ 8, ∀ a : ℕ → ℝ,
    (∀ m, HasDensity (Component m) (a m)) →
    1 - (∑ m ∈ range (2^R+1), a m) ∈ Set.Icc (0:ℝ) (K*r^R) :=
  Plan.component_tail_local mainCadence.tuned suitable (mainCadence.local_estimate flexible) r
    (base_eq.trans_lt hr)

theorem labels_card :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, ∀ f : ℕ → ℕ, Persistent f →
      (((Icc 1 (2^q)).image f).card:ℝ) ≤ C * (19274438/10000000:ℝ)^q := by
  rw [show (19274438/10000000:ℝ) = 2*mainCadence.tuned.localBase by rw [base_eq]; norm_num]
  exact Plan.labels_card_local mainCadence.tuned suitable (mainCadence.tuned_one flexible (by decide))

theorem tags_card :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ,
      ((tags (2^q)).card:ℝ) ≤ C * (19274438/10000000:ℝ)^q := by
  rw [show (19274438/10000000:ℝ) = 2*mainCadence.tuned.localBase by rw [base_eq]; norm_num]
  exact Plan.tags_card_local mainCadence.tuned suitable (mainCadence.tuned_one flexible (by decide))

end Collatz.Barrier.Strong.Factor.Six.Tight
