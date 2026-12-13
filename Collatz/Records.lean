import Collatz.Survival

/-!
Short certificates of individual first descents. These give lower bounds
on the required horizon. No record maximality is assumed or proved here.
-/
namespace Collatz

def checkDrop (n x : Nat) : Nat → Bool
  | 0 => decide (x < n)
  | k+1 => decide (n ≤ x) && checkDrop n (step x) k

def FirstDrop (n k : Nat) : Prop :=
  (∀ j < k, n ≤ orbit n j) ∧ orbit n k < n

theorem checkDrop_iff (n x k : Nat) : checkDrop n x k = true ↔
    (∀ j < k, n ≤ orbit x j) ∧ orbit x k < n := by
  induction k generalizing x with
  | zero => simp [checkDrop, orbit, run]
  | succ k ih =>
    rw [checkDrop, Bool.and_eq_true, decide_eq_true_eq, ih]
    have e (j : Nat) : orbit x (j+1) = orbit (step x) j := run_first _ _ _
    rw [e k]
    constructor
    · rintro ⟨a,b,c⟩
      refine ⟨?_, c⟩
      intro j hj
      cases j with
      | zero => exact a
      | succ j => rw [e]; exact b j (by omega)
    · rintro ⟨a,b⟩
      exact ⟨a 0 (by omega), fun j hj => by rw [← e]; exact a _ (by omega), b⟩

theorem drop_lower {L n t k : Nat} (hL : 2 ≤ L) (lo : 2^(L-1) ≤ n) (hi : n < 2^L)
    (hd : FirstDrop n t) (hz : Z L k = 0) : t ≤ k := by
  obtain ⟨j,hj,he⟩ := (Z_zero _ _ hL).mp hz n lo hi
  exact Nat.le_trans (Nat.le_of_not_gt fun e => Nat.not_le_of_gt he (hd.1 j e)) hj

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem witness_34 : FirstDrop 12235060455 547 := by
  apply (checkDrop_iff _ _ _).mp
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem witness_40 : FirstDrop 898696369947 550 := by
  apply (checkDrop_iff _ _ _).mp
  decide +kernel

theorem sixteen_insufficient : Z 34 (16*34) ≠ 0 := by
  intro h
  have a := drop_lower (by decide : 2 ≤ 34) (by decide) (by decide) witness_34 h
  omega

theorem forty_lower {k : Nat} (h : Z 40 k = 0) : 550 ≤ k :=
  drop_lower (by decide : 2 ≤ 40) (by decide) (by decide) witness_40 h

end Collatz
