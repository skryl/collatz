import Collatz.StrongTransferFast

/-!
# Absorbing the local rate with no loss in the 128-step clock

Take the greatest virtual stopping rank through R+R/184 whose geometric
factor pays for the local exceptions. The sharper reserve inequality
with multiplier 1380 permits the entire range.
-/

namespace Collatz.Barrier.Strong.Sharp

open scoped Classical

private def pays (R q : ℕ) : Prop :=
  (9657251/10000000:ℝ)^R ≤ (9659067/10000000:ℝ)^q

noncomputable def rank (R : ℕ) : ℕ :=
  Nat.findGreatest (pays R) (R + R/184)

private theorem initial (R : ℕ) : pays R R :=
  pow_le_pow_left₀ (by norm_num) (by norm_num) _

theorem rank_bounds (R : ℕ) : R ≤ rank R ∧ rank R ≤ R+R/184 :=
  ⟨Nat.le_findGreatest (by omega) (initial R),
    Nat.findGreatest_le (P := pays R) _⟩

private theorem comparison (R : ℕ) :
    (9659067/10000000:ℝ)^(rank R+1) ≤ (9657251/10000000:ℝ)^R := by
  by_cases h : rank R < R + R/184
  · have hh := Nat.findGreatest_is_greatest (P := pays R)
      (show rank R < rank R + 1 by omega) h
    exact le_of_not_ge hh
  let a : ℝ := 9659067/10000000
  let b : ℝ := 9657251/10000000
  have ha : 0 < a := by unfold a; norm_num
  have hb : 0 < b := by unfold b; norm_num
  have hp : a^185 ≤ b^184 := by unfold a b; norm_num
  apply le_of_pow_le_pow_left₀ (by decide : 184 ≠ 0) (by positivity)
  rw [← pow_mul, pow_right_comm b]
  exact (pow_le_pow_of_le_one ha.le (by unfold a; norm_num)
    (by omega : 185*R ≤ (rank R + 1)*184)).trans (by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) hp _)

noncomputable def tuned : Plan.Scheme :=
  { schedule with
    stage := rank
    base := 9657251/10000000
    base_ge := by norm_num
    scales := by
      intro R
      obtain ⟨hl,hu⟩ := rank_bounds R
      dsimp [schedule,liftRank]
      omega }

theorem certificate : Plan.Certificate tuned := by
  constructor
  · refine Plan.enough tuned 79 49 1380 (by decide) (by decide) (by decide) ?_ ?_
    · intro R
      exact Nat.mul_le_mul_left _ (rank_bounds R).1
    intro R q h
    have := (rank_bounds R).2
    dsimp [tuned,schedule,liftRank] at *
    omega
  · intro R
    exact Nat.findGreatest_spec (P := pays R)
      (show R ≤ R + R/184 by omega) (initial R)
  intro R
  have h := comparison R
  rw [pow_succ] at h
  change (9659067/10000000:ℝ)^rank R ≤ 2 * (9657251/10000000:ℝ)^R
  linarith only [h, show 0 ≤ (9659067/10000000:ℝ)^rank R by positivity]

end Collatz.Barrier.Strong.Sharp
