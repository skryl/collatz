import Collatz.StrongPassCover
import Collatz.BarrierPlanFast

/-!
# An earlier stop for the adaptive schedule

Use the original schedule with parameter R + R/185, but stop as
soon as the path reaches rank R + R/162. This leaves 79R steps
for the short barrier argument within the original 128-step budget.
-/

namespace Collatz.Barrier.Strong.Fast

open Finset Collatz.Descent
open scoped Classical

def stage (R : ℕ) : ℕ := R + R/185

theorem enough : Plan.Enough schedule := by
  refine Plan.enough schedule 79 49 1320 (by decide) (by decide) (by decide) ?_ ?_
  · intro R
    dsimp [schedule]
    omega
  intro R q h
  dsimp [schedule, liftRank] at *
  omega

theorem route {R r n : ℕ} (hR : 10000000 ≤ R) (hn : n ∈ octave r)
    (hm : Descent.Avoids R (128*r) n) (q : ℕ) (hq : liftRank R < q) (hr : q ≤ r)
    {t s : ℕ} (ht : Adaptive.Ready (stage R) r q t) (hu : shortcut^[t] n ≤ 2^q)
    (ha : Near q n t (shortcut^[t] n) s) :
    n ∈ Adaptive.exceptions r (stage R) ∪
        landingCover r (liftRank R) (lowerBad R (liftRank R)) :=
  Plan.route schedule enough hR hn hm q hq hr ht hu ha

end Collatz.Barrier.Strong.Fast
