import Collatz.ForcedRemainder

/-!
# Bounding the inverse numerator by the costs at the same depths
-/

namespace Collatz.Carry.Forced

open Finset Function Filter Topology
open scoped Classical

/-- Remove all time beyond the worst cost by doubling the target.
The next inverse odd move consumes at least one further step. -/
theorem short_tail {n t y : ℕ} (h : Within (n+1) t y) :
    ∃ e z : ℕ, 0 < e ∧ e ≤ t ∧ 2^e*y = 3*z+1 ∧
      Within n (t-e) z ∧ t-e+1 ≤ worst (n+1) := by
  by_cases ht : worst (n+1) ≤ t
  · let k := t-worst (n+1)
    obtain ⟨a,z,ha,ha',he,hz⟩ :=
      covers_worst (n+1) _ (unit_double k (within_unit h))
    refine ⟨a+k,z,by omega,by unfold k; omega,?_,?_,by unfold k; omega⟩
    · rw [pow_add,mul_assoc,he]
    · rwa [show t-(a+k) = worst (n+1)-a by unfold k; omega]
  · obtain ⟨a,z,ha,ha',he,hz⟩ := h
    exact ⟨a,z,ha,ha',he,hz,by omega⟩

/-- An upper bound for twice the numerator. -/
noncomputable def envelope : ℕ → ℕ
  | 0 => 0
  | n+1 => 3 * envelope n + 2 ^ worst (n+1)

theorem controlled_twice {j t y : ℕ} (h : Within j t y) :
    ∃ x : ℕ, x%3 ≠ 0 ∧ shortcut^[t] x = y ∧ oddInputs t x = j ∧
      2 * Barrier.offset t x ≤ envelope j := by
  induction j generalizing t y with
  | zero =>
    have hu : y%3 ≠ 0 := h
    refine ⟨2^t*y,unit_double t hu,(doubles t y).1,(doubles t y).2,?_⟩
    rw [Barrier.offset,(doubles t y).1,(doubles t y).2,pow_zero,one_mul,Nat.sub_self]
    exact Nat.zero_le _
  | succ j ih =>
    obtain ⟨e,z,he,ht,hz,hw,hp⟩ := short_tail h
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
    rw [pow_succ] at hb
    rw [envelope]
    omega

theorem bits_of_envelope {j m : ℕ} (hm : envelope j < 2 * 2^m) :
    bitsNeeded j ≤ m := by
  apply (bits_iff_some_time j m).mpr
  refine ⟨worst j,Eventually.of_forall fun y hy => ?_⟩
  obtain ⟨x,hx,ht,hj,ha⟩ := controlled_twice (covers_worst j y hy)
  exact ⟨x,hx,ht,hj,by omega⟩

theorem four_of_small {j : ℕ} (h : envelope j < 32*2^worst j) :
    bitsNeeded j ≤ worst j + 4 := by
  apply bits_of_envelope
  rw [pow_add]
  omega

end Collatz.Carry.Forced
