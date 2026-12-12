import Collatz.BarrierPadeBounds
import Collatz.SharpObstruction

/-!
# Separation with the symmetric degree choice

Use the same finite coefficient argument at the degrees of the first
binary barrier theorem.
-/

namespace Collatz.Barrier

/-- Large noncoincident binary and ternary multiples with small cofactors
cannot be within one cofactor bound of each other. -/
theorem obstruction {P a c u v : ℕ} (hP : 10000 ≤ P) (ha : 17*P ≤ a) (hc : 11*P ≤ c)
    (hu : 0 < u) (hv : 0 < v) (hu' : u ≤ 2^(P+10)) (hv' : v ≤ 2^(P+10))
    (hd : (2:ℕ)^a*u ≠ 3^c*v) :
    2^(P+10) < Nat.dist (2^a*u) (3^c*v) := by
  refine Strong.obstruction_of_bounds 14 5 5 9 9 59 36 2 (min (a/27) (c/18))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ?_ ?_ (by omega) (by intros; omega) hu hv hu' hv' hd
  · intro l
    simpa only [Pade.mainPart, Strong.Pade.mainPart, two_mul] using Pade.main_small l
  · exact Pade.rem_small

end Collatz.Barrier
