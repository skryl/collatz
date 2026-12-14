import Collatz.BinaryPair

/-!
# Waiting at a positive gap

The relevant order is v₂(3^k-1). Doubling k adds at most two to
the order. This suffices to pay for all delays up to height H with
a linear total budget.
-/
namespace Collatz

private theorem three_gt {k : Nat} (hk : 0<k) : 1 < 3^k := by
  cases k with
  | zero => omega
  | succ k =>
    rw [Nat.pow_succ]
    have := Nat.pow_pos (by decide : 0<3) (n := k)
    omega

private theorem three_eight (k : Nat) : 3^k%8=1 ∨ 3^k%8=3 := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

theorem three_odd (k : Nat) : 3^k%2=1 := by
  have := three_eight k
  omega

private theorem factor_unique {a b c d : Nat}
    (h : 2^a*(2*c+1)=2^b*(2*d+1)) : a=b := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => rfl
    | succ b => rw [Nat.pow_zero,Nat.one_mul,Nat.pow_succ',Nat.mul_assoc 2] at h; omega
  | succ a ih =>
    cases b with
    | zero => rw [Nat.pow_zero,Nat.one_mul,Nat.pow_succ',Nat.mul_assoc 2] at h; omega
    | succ b =>
      rw [Nat.pow_succ',Nat.pow_succ' (n := b),Nat.mul_assoc 2,Nat.mul_assoc 2 (2^b)] at h
      exact congrArg Nat.succ (ih (by omega))

noncomputable def gapOrder (k : Nat) : Nat :=
  if hk : 0<k then Classical.choose (factor_two (Nat.sub_pos_of_lt (three_gt hk))) else 0

theorem order_spec {k : Nat} (hk : 0<k) :
    ∃ a, 3^k-1=2^(gapOrder k)*(2*a+1) := by
  rw [gapOrder,dite_eq_left hk]
  exact Classical.choose_spec (factor_two (Nat.sub_pos_of_lt (three_gt hk)))

theorem order_pos {k : Nat} (hk : 0<k) : 0<gapOrder k := by
  obtain ⟨a,ha⟩ := order_spec hk
  apply Classical.byContradiction
  intro h
  rw [Nat.eq_zero_of_not_pos h,Nat.pow_zero,Nat.one_mul] at ha
  have := three_odd k
  omega

theorem order_odd (k : Nat) : gapOrder (2*k+1)=1 := by
  obtain ⟨a,ha⟩ := order_spec (by omega : 0<2*k+1)
  have h : 3^(2*k)%8=1 := by
    clear ha a
    rw [Nat.pow_mul,show 3^2=9 by rfl]
    induction k with
    | zero => rfl
    | succ k ih => rw [Nat.pow_succ]; omega
  rw [Nat.pow_succ] at ha
  exact factor_unique (c := a) (d := (3^(2*k)*3-1)/4) (by rw [← ha,Nat.pow_one]; omega)

private theorem order_mul {k i a : Nat} (hk : 0<k) (h : 3^k+1=2^i*(2*a+1)) :
    gapOrder (2*k)=gapOrder k+i := by
  obtain ⟨b,hb⟩ := order_spec hk
  obtain ⟨c,hc⟩ := order_spec (by omega : 0<2*k)
  have he : 3^k = 2^(gapOrder k)*(2*b+1)+1 := by have := three_gt hk; omega
  apply factor_unique (c := c) (d := 2*b*a+b+a)
  rw [← hc,Nat.pow_add,Nat.pow_mul',Nat.pow_two]
  have h₁ : 3^k*3^k-1 = (3^k-1)*(3^k+1) := by
    rw [he]
    grind
  rw [h₁,hb,h]
  grind

theorem order_double {k : Nat} (hk : 0<k) : gapOrder (2*k) ≤ gapOrder k+2 := by
  rcases three_eight k with he|he
  · have h := order_mul (i := 1) (a := (3^k+1)/4) hk (by rw [Nat.pow_one]; omega)
    omega
  · exact Nat.le_of_eq (order_mul (i := 2) (a := (3^k+1)/8) hk (by rw [show 2^2=4 by rfl]; omega))

theorem order_double_even {k : Nat} (hk : 0<k) (he : k%2=0) :
    gapOrder (2*k) = gapOrder k+1 := by
  have hp : 3^k%8=1 := by
    have h (n : Nat) : 3^(2*n)%8=1 := by
      rw [Nat.pow_mul,show 3^2=9 by rfl]
      induction n with
      | zero => rfl
      | succ n ih => rw [Nat.pow_succ]; omega
    rw [show k=2*(k/2) by omega]
    exact h _
  exact order_mul (i := 1) (a := (3^k+1)/4) hk (by rw [Nat.pow_one]; omega)

noncomputable def waitingCost (k : Nat) : Nat := if k=0 then 0 else gapOrder k+1

noncomputable def totalCost : Nat → Nat
  | 0 => 0
  | k+1 => totalCost k + waitingCost (k+1)

theorem waiting_odd (k : Nat) : waitingCost (2*k+1)=2 := by
  simp [waitingCost,order_odd]

private theorem total_double (k : Nat) : totalCost (2*k) ≤ totalCost k + 4*k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : waitingCost (2*(k+1)) ≤ waitingCost (k+1)+2 := by
      have := order_double (by omega : 0<k+1)
      simp only [waitingCost,ite_eq_right (by omega : 2*(k+1)≠0),ite_eq_right (by omega : k+1≠0)]
      omega
    rw [Nat.mul_succ] at h
    change waitingCost (2*k+1+1) ≤ waitingCost (k+1)+2 at h
    rw [Nat.mul_succ,totalCost,totalCost,show totalCost (k+1) = totalCost k + waitingCost (k+1) by rfl,waiting_odd]
    omega

theorem totalCost_le (k : Nat) : totalCost k ≤ 4*k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hz : k=0
    · subst k; simp [totalCost]
    have h := total_double (k/2)
    have := ih (k/2) (by omega)
    rcases Nat.mod_two_eq_zero_or_one k with he|ho
    · have eq : totalCost k=totalCost (2*(k/2)) := congrArg _ (by omega)
      omega
    · have eq : totalCost k=totalCost (2*(k/2)+1) := congrArg _ (by omega)
      rw [totalCost,waiting_odd] at eq
      omega

theorem waitingCost_le (k : Nat) : waitingCost k ≤ 4*k := by
  cases k with
  | zero => simp [waitingCost]
  | succ k =>
    have := totalCost_le (k+1)
    rw [totalCost] at this
    omega

end Collatz
