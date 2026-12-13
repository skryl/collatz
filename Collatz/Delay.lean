import Collatz.Waiting

/-!
# Accounting for individual holding steps

At a positive gap k, put v = v₂(3^k-1). Charge the order of the
offset while below v and charge v+1 at or above v, including zero.
Each holding step lowers the mean charge by at least one.
-/
namespace Collatz

def pending : Nat → Int → Nat
  | 0, _ => 1
  | n+1, x => if x%2=0 then pending n (x/2)+1 else 0

theorem pending_le (n : Nat) (x : Int) : pending n x ≤ n+1 := by
  induction n generalizing x with
  | zero => simp [pending]
  | succ n ih =>
    rw [pending]
    have := ih (x/2)
    split <;> omega

private theorem pending_split (n : Nat) (x y : Int) (hy : y%2=1) :
    pending (n+1) x + pending (n+1) (3*x-2^n*y) ≤ 2*pending n x := by
  induction n generalizing x with
  | zero =>
    simp only [pending,Int.pow_zero,Int.one_mul]
    split <;> split <;> omega
  | succ n ih =>
    rw [pending,show pending (n+1+1) (3*x-2^(n+1)*y) =
      if (3*x-2^(n+1)*y)%2=0 then pending (n+1) ((3*x-2^(n+1)*y)/2)+1 else 0 by rfl]
    rw [Int.pow_succ',Int.mul_assoc 2]
    by_cases h : x%2=0
    · rw [ite_eq_left h,ite_eq_left (by omega : (3*x-2*(2^n*y))%2=0),
        show (3*x-2*(2^n*y))/2=3*(x/2)-2^n*y by omega,
        show pending (n+1) x = pending n (x/2)+1 by rw [pending,ite_eq_left h]]
      have := ih (x/2)
      omega
    · rw [ite_eq_right h,ite_eq_right (by omega : (3*x-2*(2^n*y))%2≠0)]
      exact Nat.zero_le _

noncomputable def Offset.delay (s : Offset) : Nat :=
  if s.gap=0 then 0 else pending (gapOrder s.gap) s.delta

theorem Offset.delay_le (s : Offset) : s.delay ≤ waitingCost s.gap := by
  unfold delay waitingCost
  split
  · exact Nat.le_refl _
  · exact pending_le _ _

theorem Offset.delay_bound (s : Offset) : s.delay ≤ 4*s.gap :=
  Nat.le_trans s.delay_le (waitingCost_le _)

theorem Offset.delay_odd (s : Offset) (ho : s.delta%2≠0) : s.delay=0 := by
  unfold delay
  split
  · rfl
  · rename_i h
    obtain ⟨v,hv⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (order_pos (by omega : 0<s.gap)))
    rw [hv,pending,ite_eq_right ho]

theorem Offset.holding (s : Offset) (hk : 0<s.gap) (he : s.delta%2=0) :
    s.left.delay + s.right.delay + 2 ≤ 2*s.delay := by
  obtain ⟨a,ha⟩ := order_spec hk
  obtain ⟨v,hv⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (order_pos hk))
  rw [← Nat.add_one] at hv
  rw [hv] at ha
  have ha' : (3:Int)^s.gap=2*(2^v*(2*(a:Int)+1))+1 := by
    have h : 3^s.gap=2*(2^v*(2*a+1))+1 := by
      rw [Nat.pow_succ',Nat.mul_assoc 2] at ha
      have := Nat.pow_pos (by decide : 0<3) (n := s.gap)
      omega
    simpa using congrArg (fun x : Nat => (x:Int)) h
  have hq : (3*s.delta+1-3^s.gap)/2 = 3*(s.delta/2)-(2:Int)^v*(2*(a:Int)+1) := by
    rw [ha']
    omega
  simp only [left,right,he,ite_true,delay,ite_eq_right (by omega : s.gap≠0),hv,hq]
  rw [show pending (v+1) s.delta = pending v (s.delta/2)+1 by rw [pending,ite_eq_left he]]
  have := pending_split v (s.delta/2) (2*(a:Int)+1) (by omega)
  omega

end Collatz
