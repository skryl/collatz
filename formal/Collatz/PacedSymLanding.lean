import Collatz.PacedSym
import Collatz.PacedRelay

/-!
# First landings from the variable-length slope estimate

The prior landing estimate has no clock restriction. For this part
a fixed descent of q/2925 suffices, since the 55-step clock has
already been established with the variable drop.
-/

namespace Collatz.Barrier.Strong.Sym

open Finset Collatz.Descent Collatz.Mean
open scoped Classical

private theorem covered : mainCadence.Cover := by
  intro R hR Q hQ
  dsimp [mainCadence,mainBudget,Plan.Paced.Mode.divisor,Plan.Paced.Mode.extra] at hQ ⊢
  exact ⟨91,by omega,by omega⟩

noncomputable def relay := mainCadence.relay covered

theorem relay_suitable : Plan.Suitable relay :=
  mainCadence.relay_suitable covered rfl (by norm_num)

theorem relay_rate (h : UniformRate) : Plan.Rate relay :=
  mainCadence.relay_rate covered rfl (flexible_of_uniform h)

theorem uniform_prior (h : UniformRate) (c : ℝ) (hc : 1 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℕ, ∀ X ≥ 2^R, ∀ A : Finset ℕ,
      (((Icc 1 X).filter (BadLanding R A)).card:ℝ) ≤ K * X * c^R *
        ((964898/1000000:ℝ)^R + A.card / (2:ℝ)^R) :=
  Plan.uniform_prior relay relay_suitable (relay_rate h) c hc

theorem paced_landing (h : UniformRate) (c : ℝ) (hc : 1 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℕ, ∀ X ≥ 2^R, ∀ A : Finset ℕ,
      (((Icc 1 X).filter (Rejected R A (55*(X.log2+1)))).card : ℝ) ≤
        K * X * c^R * ((964898/1000000:ℝ)^R + A.card / (2:ℝ)^R) :=
  Plan.landing_of_avoidance relay relay_suitable (relay_rate h) le_rfl
    (fun X => 55*(X.log2+1)) (paced_avoidance h) c hc

end Collatz.Barrier.Strong.Sym
