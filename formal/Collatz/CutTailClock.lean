import Collatz.CutResidual

/-!
# Bounding the observation time from the odd count
-/

namespace Collatz.Cut.Tail

open Finset Function Filter
open scoped Classical

open Clock

noncomputable def waitTime (M : ℕ) := (range M).sup (shortcutVisit 1)

theorem before_hit {x j : ℕ} (hx : Reaches x) (hw : 2 < shortcut^[j] x) :
    j < shortcutVisit 1 x := by
  by_contra! h
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' h
  rw [iterate_add_apply,shortcutVisit_spec ((reaches_iff_shortcut _).mp hx)] at hw
  rcases low_cycle l with h|h <;> omega

private theorem not_small {j x : ℕ} (hx : 0 < x) (hw : 2 < shortcut^[j] x) :
    ∀ i < j-waitTime 8194, 8192 ≤ shortcut^[i] x := by
  intro i hi
  by_contra! hs
  have hy := Phase.reaches_small (Bias.iter_pos hx i) (by omega)
  have hb : shortcutVisit 1 (shortcut^[i] x) ≤ waitTime 8194 :=
    le_sup (f:=shortcutVisit 1) (mem_range.mpr (by omega))
  have hl : 2 < shortcut^[j-i] (shortcut^[i] x) := by
    rwa [← iterate_add_apply, Nat.sub_add_cancel (by omega)]
  have ht := before_hit hy hl
  omega

/-- This bound also applies before a first visit below 8192. -/
theorem prefix_time {x t b : ℕ} (hx : 0 < x) (hb : x < 2^b)
    (ha : ∀ i < t, 8192 ≤ shortcut^[i] x) :
    147*t < 233*oddInputs t x + 147*b := by
  let u := oddInputs t x
  have hc : 2^t*8192^u < (3*8192+1)^u*2^b :=
    (Nat.le_mul_of_pos_right _ (Bias.iter_pos hx t)).trans_lt
      ((Phase.odd_upper 8192 t x ha).trans_lt (Nat.mul_lt_mul_of_pos_left hb (by positivity)))
  have ht : (2^t*8192^u)^147 < (2^233*8192^147)^u*(2^b)^147 := by
    apply (Nat.pow_lt_pow_left hc (by decide : 147 ≠ 0)).trans_le
    rw [mul_pow,← pow_mul,mul_comm _ 147,pow_mul]
    exact Nat.mul_le_mul_right _
      (Nat.pow_le_pow_left (by decide : (3*8192+1)^147 ≤ (2:ℕ)^233 * 8192^147) _)
  apply (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp
  change 2^(147*t) < 2^(233*u+147*b)
  apply Nat.lt_of_mul_lt_mul_right (a:=8192^(147*u))
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul,← pow_mul,← pow_mul,
    mul_comm t 147,mul_comm u 147,mul_comm b 147,mul_right_comm (2^(233*u)),
    ← pow_add] at ht
  exact ht

noncomputable def horizon (A U : ℕ) := (233*U+146)/147+(A+1)+waitTime 8194

theorem time_bound {x j A U : ℕ} (hx : 0 < x) (hb : x < 2^(A+1))
    (hw : 2 < shortcut^[j] x) (hu : oddInputs j x ≤ U) :
    j < horizon A U := by
  have ht := prefix_time hx hb (not_small hx hw)
  have hi := (count_step_bound (Nat.sub_le j (waitTime 8194)) x).1
  unfold horizon
  omega

end Collatz.Cut.Tail
