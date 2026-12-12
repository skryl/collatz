import Collatz.FactorTrace
import Collatz.PacedFactorTable
import Collatz.PacedFactorLanding

/-!
# Descent, landing and image bounds with independent block lengths
-/

namespace Collatz.Barrier.Strong.Factor

open Finset Function Mean Branch Trace Descent Plan.Paced
open scoped Classical


theorem avoidance (r : ℝ) (hr : 964589/1000000 < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ R X : ℕ,
      (((Icc 1 X).filter (Descent.Avoids R (56*(X.log2+1)))).card:ℝ) ≤ K * X * r^R :=
  paced_avoidance uniform r hr

/-- Ordinary dynamics with the clock and target written out. -/
theorem descent : ∃ K : ℝ, 0 < K ∧ ∀ B > 0, ∀ X : ℕ,
    (((Icc 1 X).filter fun n => ∀ j, 84*j ≤ 7672*(X.log2+1) →
      B < collatz^[j] n).card:ℝ) * (B:ℝ)^(5201/100000:ℝ) ≤ K * X := by
  obtain ⟨K,hK,h⟩ := paced_ordinary uniform
  refine ⟨K,hK,fun B hB X => ?_⟩
  specialize h B hB X
  unfold stalled at h
  rwa [← Nat.mul_assoc, show (137:ℕ)*56 = 7672 by decide] at h

theorem deadlines (C : ℕ) (a : ℝ)
    (pair : (C,a) ∈ ([(33,50690/1000000),(34,50773/1000000),(35,50932/1000000),(36,51040/1000000),
      (37,51127/1000000),(38,51198/1000000),(39,51276/1000000),(40,51392/1000000),
      (41,51430/1000000),(42,51472/1000000),(43,51533/1000000),(44,51617/1000000),
      (45,51672/1000000),(46,51706/1000000),(47,51735/1000000),(48,51778/1000000),
      (49,51827/1000000),(50,51845/1000000),(51,51879/1000000),(52,51923/1000000),
      (53,51950/1000000),(54,51965/1000000),(55,51975/1000000)] : List (ℕ × ℝ))) :
    ∃ K : ℝ, 0 < K ∧ ∀ B > 0, ∀ X : ℕ,
      (stalled C B X).card * (B:ℝ)^a ≤ K * X :=
  earlier_clocks uniform C a pair

theorem landing (c : ℝ) (hc : 1 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℕ, ∀ X ≥ 2^R, ∀ A : Finset ℕ,
      (((Icc 1 X).filter (Rejected R A (56*(X.log2+1)))).card : ℝ) ≤
        K * X * c^R * ((964589/1000000:ℝ)^R + A.card / (2:ℝ)^R) :=
  paced_landing uniform c hc

theorem powers :
    ∃ a b : ℕ → ℝ, (∀ j, HasDensity (Member j) (a j)) ∧
      (∀ m, HasDensity (Component m) (b m)) ∧ HasSum a (b 1) ∧ HasSum b 1 ∧
      ∀ p : ℝ, 94799/100000 ≤ p → p < 1 →
        Summable (fun j => (a j)^p) ∧ Summable (fun m => (b m)^p) :=
  mass_powers uniform

private theorem fixed_images :
    ∃ K : ℝ, 0 < K ∧ ∀ k s : ℕ,
      ((jointImage (8*k) s k).card:ℝ) ≤ K*(1929178/1000000:ℝ)^k := by
  obtain ⟨K,hK,h⟩ := images
  exact ⟨K,hK,fun k s => h k s _ (by omega)⟩

/-- Visits by an orbit segment with no repeated term. -/
theorem visits :
    ∃ K : ℝ, 0 < K ∧ ∀ x L s k : ℕ,
      Set.InjOn (fun i : ℕ => shortcut^[i] x) {i : ℕ | i < L} →
      (((range L).filter fun i => shortcut^[i] x ∈ Ico s (s+2^k)).card : ℝ) ≤
        K*(1929178/1000000:ℝ)^k + ↑(8*k : ℕ) :=
  Slope.visits (T := fun k => 8*k) fixed_images

/-- Periodic points from all cycles can be counted together. -/
theorem periodic :
    ∃ K : ℝ, 0 < K ∧ ∀ (A : Finset ℕ) (s k : ℕ), A ⊆ Ico s (s+2^k) →
      (∀ x ∈ A, ∃ j : ℕ, 0 < j ∧ shortcut^[j] x = x) →
      (A.card : ℝ) ≤ K*(1929178/1000000:ℝ)^k :=
  Slope.periodic (T := fun k => 8*k) fixed_images

end Collatz.Barrier.Strong.Factor
