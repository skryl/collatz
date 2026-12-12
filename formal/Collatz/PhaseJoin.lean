import Collatz.BranchComponents
import Collatz.BiasTargets
import Collatz.ClockDeadline

/-!
# Finite-time arrival at a common orbit
-/

namespace Collatz.Phase

open Filter Clock

/-- Two ordinary orbits meet within the specified horizon on both sides. -/
def Meet (k x y : ℕ) : Prop := ∃ i ≤ k, ∃ j ≤ k, collatz^[i] x = collatz^[j] y

/-- Almost every member of a fixed component meets its least member
within ten steps per bit, allowing different times on each side. -/
theorem joined_early (m : ℕ) :
    Bias.Rare (fun N n => Branch.Component m n ∧ ¬ Meet (10 * bits N) n m) := by
  apply Bias.Rare.of_targets
  intro z hz
  have hl : Bias.Rare (fun N n => Deadline.Late (8 * bits N) z n) := by
    apply late_limit z hz
    apply threshold_atTop _ rate_lt_eight
    apply tendsto_const_nhds.congr
    intro N
    rw [Nat.cast_mul, Nat.cast_ofNat,
      mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (bits_pos N).ne')]
  obtain ⟨u,v,hj⟩ := Branch.least_join z
  apply hl.sub
  filter_upwards [bits_atTop.eventually (eventually_ge_atTop (u+v))] with N hN n _ _ hn
  obtain ⟨⟨i,hi⟩,hm,hno⟩ := hn
  refine ⟨⟨_,(Deadline.exact_time i n).trans hi⟩,?_⟩
  rintro ⟨j,hk,h⟩
  have hm' : Branch.least z = m := by rw [← h, Branch.least_iter]; exact hm
  exact hno ⟨u+j, by omega, v, by omega, by rw [Function.iterate_add_apply, h, hj, hm']⟩

end Collatz.Phase
