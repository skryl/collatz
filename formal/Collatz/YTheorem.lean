import Collatz.YTrace
import Collatz.PacedYMoment

/-!
# Descent, landing and image bounds with independent block lengths
-/

namespace Collatz.Barrier.Strong.Y

open Finset Function Mean Branch Trace Descent Plan.Paced
open scoped Classical


/-- Ordinary dynamics with the clock and target written out. -/
theorem descent : ∃ K : ℝ, 0 < K ∧ ∀ B > 0, ∀ X : ℕ,
    (((Icc 1 X).filter fun n => ∀ j, 84*j ≤ 8768*(X.log2+1) →
      B < collatz^[j] n).card:ℝ) * (B:ℝ)^(1271/25000:ℝ) ≤ K * X := by
  obtain ⟨K,hK,h⟩ := ordinary
  refine ⟨K,hK,fun B hB X => ?_⟩
  specialize h B hB X
  unfold stalled at h
  rwa [← Nat.mul_assoc, show (137:ℕ)*64 = 8768 by decide] at h

theorem deadlines (C : ℕ) (a : ℝ)
    (pair : (C,a) ∈ ([(60,5079/100000), (56,5074/100000), (52,1013/20000),
      (49,253/5000), (46,101/2000), (42,5038/100000), (40,100631/2000000),
      (39,201/4000)] : List (ℕ × ℝ))) :
    ∃ K : ℝ, 0 < K ∧ ∀ B > 0, ∀ X : ℕ,
      (stalled C B X).card * (B:ℝ)^a ≤ K * X :=
  earlier_clocks uniform C a pair

theorem landing (c : ℝ) (hc : 1 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℕ, ∀ X ≥ 2^R, ∀ A : Finset ℕ,
      (((Icc 1 X).filter (Rejected R A (64*(X.log2+1)))).card : ℝ) ≤
        K * X * c^R * ((965374/1000000:ℝ)^R + A.card / (2:ℝ)^R) :=
  paced_landing uniform c hc

theorem powers :
    ∃ a b : ℕ → ℝ, (∀ j, HasDensity (Member j) (a j)) ∧
      (∀ m, HasDensity (Component m) (b m)) ∧ HasSum a (b 1) ∧ HasSum b 1 ∧
      ∀ p : ℝ, 23729/25000 ≤ p → p < 1 →
        Summable (fun j => (a j)^p) ∧ Summable (fun m => (b m)^p) :=
  mass_powers uniform

private theorem fixed_images :
    ∃ K : ℝ, 0 < K ∧ ∀ k s : ℕ,
      ((jointImage (9*k) s k).card:ℝ) ≤ K*(1930748/1000000:ℝ)^k := by
  obtain ⟨K,hK,h⟩ := images
  exact ⟨K,hK,fun k s => h k s _ (by omega)⟩

/-- Visits by an orbit segment with no repeated term. -/
theorem visits :
    ∃ K : ℝ, 0 < K ∧ ∀ x L s k : ℕ,
      Set.InjOn (fun i : ℕ => shortcut^[i] x) {i : ℕ | i < L} →
      (((range L).filter fun i => shortcut^[i] x ∈ Ico s (s+2^k)).card : ℝ) ≤
        K*(1930748/1000000:ℝ)^k + ↑(9*k : ℕ) :=
  Slope.visits (T := fun k => 9*k) fixed_images

/-- Periodic points from all cycles can be counted together. -/
theorem periodic :
    ∃ K : ℝ, 0 < K ∧ ∀ (A : Finset ℕ) (s k : ℕ), A ⊆ Ico s (s+2^k) →
      (∀ x ∈ A, ∃ j : ℕ, 0 < j ∧ shortcut^[j] x = x) →
      (A.card : ℝ) ≤ K*(1930748/1000000:ℝ)^k :=
  Slope.periodic (T := fun k => 9*k) fixed_images

end Collatz.Barrier.Strong.Y
