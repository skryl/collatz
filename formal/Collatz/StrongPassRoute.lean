import Collatz.BarrierPlanRoute

/-!
# The final stages of a short barrier transfer

At most 73 rounds suffice to descend from rank R + R / 162 to R.
An individual round may use more bits than its initial rank. Split that
round in two for the transport estimate, charging one rank in the fiber.
-/

namespace Collatz.Barrier.Strong

open Finset Function Collatz.Descent
open scoped Classical

def liftRank (R : ℕ) : ℕ := R + R/162

noncomputable def blocked (q : ℕ) : Finset ℕ :=
  (Icc 1 (2^q)).filter fun n => ∀ j ≤ q+q/14, 2^(q-q/11750) < shortcut^[j] n

/-- Short barrier input, with a uniform constant at every rank. -/
def Rate : Prop := ∃ K : ℝ, 0 < K ∧ ∀ q : ℕ,
  ((blocked q).card : ℝ) ≤ K * (2:ℝ)^q * (9657251/10000000:ℝ)^q

noncomputable def tier (R Q q : ℕ) : Finset ℕ :=
  (Icc q Q).biUnion fun r =>
    (range (79*R+1)).biUnion fun t =>
      (blocked q).biUnion (fiber r (q-1) t)

noncomputable def spoiled (R Q : ℕ) : Finset ℕ :=
  (Ioc R Q).biUnion (tier R Q)

noncomputable def lowerBad (R Q : ℕ) : Finset ℕ :=
  (Icc 1 (2^Q)).filter (Descent.Avoids R (79*R))

/-- The arithmetic at the selected rank increment. -/
noncomputable def schedule : Plan.Scheme where
  liftRank := liftRank
  stage R := R + R/185
  budget R := 79*R
  duration q := q + q/14
  drop q := q/11750
  localBase := 9657251/10000000
  base := 9657257/10000000
  base_ge := by norm_num
  local_pos := by norm_num
  local_le := by norm_num
  scales := by intro R; unfold liftRank; omega
  duration_mono := by intro x y h; dsimp; omega
  drop_mono := by intro x y h; dsimp; omega
  room := by intro q h; omega
  rounds := by
    intro R hR Q hQ
    unfold liftRank at hQ
    exact ⟨73,by omega,by omega⟩

theorem lowerBad_subset {R Q : ℕ} (hR : 10000000 ≤ R) (hQ : Q ≤ liftRank R) :
    lowerBad R Q ⊆ spoiled R Q :=
  Plan.lowerBad_subset schedule hR hQ

end Collatz.Barrier.Strong
