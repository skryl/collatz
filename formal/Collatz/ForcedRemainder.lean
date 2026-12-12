import Collatz.ForcedTable

/-!
# Controlling the inverse error at every feasible time
-/

namespace Collatz.Carry.Forced

open Finset Function Filter Topology
open scoped Classical

/-- A feasible first gap can always be chosen to leave at most three
steps more than the worst cost for the remaining count. -/
theorem first_gap {n t y : ℕ} (h : Within (n+1) t y) :
    ∃ e z : ℕ, 0 < e ∧ e ≤ t ∧ 2^e*y = 3*z+1 ∧
      Within n (t-e) z ∧ t-e ≤ worst n + 3 := by
  by_cases ht : worst n + 4 ≤ t
  · let k := t-(worst n+4)
    obtain ⟨a,z,ha,ha',he,hz⟩ := cheap_step (unit_double k (within_unit h))
    refine ⟨a+k,z,by omega,by unfold k; omega,?_,?_,by unfold k; omega⟩
    · rw [pow_add,mul_assoc,he]
    · exact (covers_worst n z hz).mono (by unfold k; omega)
  · obtain ⟨e,z,he,ht',hz,hw⟩ := h
    exact ⟨e,z,he,ht',hz,hw,by omega⟩

theorem cost_step (n : ℕ) : worst (n+1) ≤ worst n + 4 := by
  apply worst_le
  intro y hy
  obtain ⟨e,z,he,ht,hz,hz'⟩ := cheap_step hy
  exact ⟨e,z,he,by omega,hz,(covers_worst n z hz').mono (by omega)⟩

/-- Eight times this sum bounds the numerator. -/
noncomputable def allowance : ℕ → ℕ
  | 0 => 0
  | n+1 => 3 * allowance n + 2 ^ worst n

theorem controlled {j t y : ℕ} (h : Within j t y) :
    ∃ x : ℕ, x%3 ≠ 0 ∧ shortcut^[t] x = y ∧ oddInputs t x = j ∧
      Barrier.offset t x ≤ 8 * allowance j := by
  induction j generalizing t y with
  | zero =>
    have hu : y%3 ≠ 0 := h
    refine ⟨2^t*y,unit_double t hu,(doubles t y).1,(doubles t y).2,?_⟩
    rw [Barrier.offset,(doubles t y).1,(doubles t y).2,pow_zero,one_mul,Nat.sub_self]
    exact Nat.zero_le _
  | succ j ih =>
    obtain ⟨e,z,he,ht,hz,hw,hp⟩ := first_gap h
    obtain ⟨x,hx,h₁,h₂,h₃⟩ := ih hw
    have hs : shortcut^[t] x = y := by
      rw [← Nat.add_sub_of_le ht, iterate_add_apply, h₁]
      exact (one_odd he hz).1
    have hj : oddInputs t x = j+1 := by
      rw [← Nat.sub_add_cancel ht, oddInputs_add_steps, h₁, h₂]
      exact congrArg (j+·) (one_odd he hz).2
    refine ⟨x,hx,hs,hj,?_⟩
    have h₄ := Barrier.offset_eq (t-e) x
    rw [h₁,h₂] at h₄
    have h₅ := Barrier.offset_eq t x
    have hpow : 2^t*y = 2^(t-e)*(3*z+1) := by
      rw [← hz,← mul_assoc,← pow_add,Nat.sub_add_cancel ht]
    rw [hs,hj,pow_succ,hpow] at h₅
    have h₆ : Barrier.offset t x = 3*Barrier.offset (t-e) x + 2^(t-e) := by
      linear_combination h₅ - 3*h₄
    have hb := Nat.pow_le_pow_right (n := 2) (by decide) hp
    rw [pow_add] at hb
    rw [allowance]
    omega

theorem bits_of_allowance {j m : ℕ} (hm : 8 * allowance j < 2^m) :
    bitsNeeded j ≤ m := by
  apply (bits_iff_some_time j m).mpr
  refine ⟨worst j,Eventually.of_forall fun y hy => ?_⟩
  obtain ⟨x,hx,ht,hj,ha⟩ := controlled (covers_worst j y hy)
  exact ⟨x,hx,ht,hj,ha.trans_lt hm⟩

theorem six_of_small {j : ℕ} (h : allowance j < 8*2^worst j) :
    bitsNeeded j ≤ worst j + 6 := by
  apply bits_of_allowance
  rw [pow_add]
  omega

end Collatz.Carry.Forced
