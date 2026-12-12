import Collatz.BarrierPlanSites
import Collatz.BarrierPassCover

/-!
# Counting first hits on a prescribed set

Until first crossing at rank R all iterates are above the threshold.
Transport the reconstruction data over 25 consecutive blocks of at most
R−25 steps. This costs only an absolute factor in the final fiber width.
-/

namespace Collatz.Barrier

open Finset Collatz.Descent
open scoped Classical

noncomputable def sites (R Q : ℕ) (A : Finset ℕ) : Finset ℕ :=
  (Ioc R Q).biUnion fun r =>
    (range (24*R+1)).biUnion fun i =>
      A.biUnion (fiber r (R-25) i)

noncomputable def pool (R Q : ℕ) (A : Finset ℕ) : Finset ℕ :=
  A ∪ sites R Q A ∪ lowerBad R Q

theorem pool_mem {R Q n : ℕ} (hR : 10000000 ≤ R)
    (hn : n ∈ Icc 1 (2^Q)) {A : Finset ℕ} (h : Rejected R A (24*R) n) :
    n ∈ pool R Q A :=
  Plan.pool_mem schedule 25 (by decide) hR (by dsimp [schedule]; omega) hn h

noncomputable def cost (R : ℕ) (A : Finset ℕ) : ℝ :=
  (9658895/10000000:ℝ)^R + A.card / (2:ℝ)^R

theorem pool_card (h : Rate) :
    ∃ K : ℝ, 0 < K ∧ ∀ R ≥ 10000000, ∀ Q : ℕ, R ≤ Q → Q ≤ liftRank R →
      ∀ A : Finset ℕ, ((pool R Q A).card : ℝ) ≤ K * (R+1:ℝ)^4 * 2^Q * cost R A :=
  Plan.pool_card schedule 25 (by decide) h

end Collatz.Barrier
