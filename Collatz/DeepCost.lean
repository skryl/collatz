import Collatz.Waiting

/-!
# The cost of holding a congruence modulo 32

A pair of equal parity forms can agree identically modulo 32
only at gaps divisible by eight. Charge just the part of the
delay above four at such gaps. The maximum charge, summed up
to height k, is at most 3k/8.
-/
namespace Collatz

theorem power_mod_thirtytwo (k : Nat) : 3^k%32=1 ↔ k%8=0 := by
  have h (n : Nat) : 3^(8*n)%32=1 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Nat.mul_succ,Nat.pow_add,show 3^8=6561 by rfl]
      omega
  have e : 3^k%32=3^(k%8)%32 := by
    conv => lhs; rw [← Nat.mod_add_div k 8,Nat.pow_add,Nat.mul_mod,h,Nat.mul_one,Nat.mod_mod]
  rw [e]
  generalize hr : k%8=r
  have : r<8 := by omega
  match r with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide
  | _+8 => omega

theorem order_five {k : Nat} (hk : 0<k) (hm : k%8=0) : 5≤gapOrder k := by
  obtain ⟨a,ha⟩ := order_spec hk
  have hp := (power_mod_thirtytwo k).mpr hm
  by_cases he : 5≤gapOrder k
  · exact he
  have : gapOrder k=0 ∨ gapOrder k=1 ∨ gapOrder k=2 ∨ gapOrder k=3 ∨ gapOrder k=4 := by omega
  rcases this with e|e|e|e|e <;> rw [e] at ha <;> omega

noncomputable def excess (k : Nat) := waitingCost (2*k)-2

theorem excess_odd (k : Nat) : excess (2*k+1)≤2 := by
  have h := order_double (by omega : 0<2*k+1)
  rw [order_odd] at h
  simp only [excess,waitingCost,ite_eq_right (by omega : 2*(2*k+1)≠0)]
  omega

theorem excess_even {k : Nat} (hk : 0<k) : excess (2*k) ≤ excess k + 1 := by
  have h := order_double_even (by omega : 0<2*k) (by omega)
  simp only [excess,waitingCost,ite_eq_right (by omega : 2*k≠0),
    ite_eq_right (by omega : 2*(2*k)≠0)]
  omega

noncomputable def excessSum : Nat → Nat
  | 0 => 0
  | k+1 => excessSum k+excess (k+1)

private theorem excessSum_double (k : Nat) : excessSum (2*k) ≤ excessSum k+3*k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he := excess_even (by omega : 0<k+1)
    rw [Nat.mul_succ] at he ⊢
    change excess (2*k+1+1) ≤ excess (k+1)+1 at he
    rw [excessSum,excessSum,show excessSum (k+1)=excessSum k+excess (k+1) by rfl]
    have := excess_odd k
    omega

theorem excessSum_le (k : Nat) : excessSum k ≤ 3*k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hz : k=0
    · subst k; simp [excessSum]
    have := excessSum_double (k/2)
    have := ih (k/2) (by omega)
    rcases Nat.mod_two_eq_zero_or_one k with he|ho
    · have eq : excessSum k=excessSum (2*(k/2)) := congrArg _ (by omega)
      omega
    · have eq : excessSum k=excessSum (2*(k/2)+1) := congrArg _ (by omega)
      rw [excessSum] at eq
      have := excess_odd (k/2)
      omega

noncomputable def deepCost (k : Nat) := if k%8=0 then waitingCost k - 4 else 0

theorem deepCost_mul (k : Nat) : deepCost (8*k) = excess k := by
  by_cases hz : k=0
  · subst k; simp [deepCost,excess,waitingCost]
  have h := order_double_even (by omega : 0<2*k) (by omega)
  have h' := order_double_even (by omega : 0<2*(2*k)) (by omega)
  rw [show 2*(2*(2*k))=8*k by omega] at h'
  simp only [deepCost,excess,ite_eq_left (by omega : 8*k%8=0),waitingCost,
    ite_eq_right (by omega : 8*k≠0),ite_eq_right (by omega : 2*k≠0)]
  omega

noncomputable def fullCost (k : Nat) := waitingCost k + 64*deepCost k
noncomputable def fullSum (k : Nat) := totalCost k + 64*excessSum (k/8)

theorem fullSum_step (k : Nat) : fullSum (k+1)=fullSum k+fullCost (k+1) := by
  rw [fullSum,fullSum,totalCost,fullCost]
  by_cases h : (k+1)%8=0
  · have he : deepCost (k+1)=excess (k/8+1) := by
      rw [← deepCost_mul,show 8*(k/8+1)=k+1 by omega]
    rw [show (k+1)/8=k/8+1 by omega,excessSum,he]
    omega
  · rw [show (k+1)/8=k/8 by omega,deepCost,ite_eq_right h]
    omega

theorem fullSum_le (k : Nat) : fullSum k ≤ 28*k := by
  have := totalCost_le k
  have := excessSum_le (k/8)
  unfold fullSum
  omega

theorem fullCost_le (k : Nat) : fullCost k ≤ 28*k := by
  cases k with
  | zero => simp [fullCost,waitingCost,deepCost]
  | succ k =>
    have := fullSum_le (k+1)
    rw [fullSum_step] at this
    omega

end Collatz
