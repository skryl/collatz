import Collatz.StrongPassCover
import Collatz.BarrierPlanSites

namespace Collatz.Barrier.Strong

open Finset

noncomputable def cost (R : ℕ) (A : Finset ℕ) : ℝ :=
  (9657251/10000000:ℝ)^R + A.card / (2:ℝ)^R

end Collatz.Barrier.Strong
