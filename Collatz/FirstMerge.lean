import Collatz.FirstBudget

/-!
# Summing the live proportions on all levels

The numerator at horizon k includes all levels from 0 through k
with common denominator 2^k. Its bound is independent of k.
-/
namespace Collatz
open scoped Classical

noncomputable def Trio.leaves : Nat → Trio → Nat
  | 0, u => if u.Live then 1 else 0
  | k+1, u => (u.next 0).leaves k + (u.next 1).leaves k

noncomputable def Trio.cost : Nat → Trio → Nat
  | 0, u => u.leaves 0
  | k+1, u => 2*u.cost k + u.leaves (k+1)

theorem Trio.cost_next (k : Nat) (u : Trio) :
    u.cost (k+1)=2^(k+1)*u.leaves 0 + (u.next 0).cost k + (u.next 1).cost k := by
  induction k with
  | zero =>
    simp only [cost,leaves]
    omega
  | succ k ih =>
    rw [cost,ih,Nat.pow_succ' (n := k+1),Nat.mul_assoc]
    simp only [cost,leaves]
    omega

theorem Trio.leaves_dead {u : Trio} (hn : ¬u.Live) (k : Nat) : u.leaves k=0 := by
  induction k generalizing u with
  | zero => simp [leaves,hn]
  | succ k ih =>
    rw [leaves,ih (fun e => hn (u.live_parent (.inl rfl) e)),
      ih (fun e => hn (u.live_parent (.inr rfl) e))]

theorem Trio.cost_dead {u : Trio} (hn : ¬u.Live) (k : Nat) : u.cost k=0 := by
  induction k with
  | zero => exact leaves_dead hn 0
  | succ k ih => rw [cost,ih,leaves_dead hn]

theorem Trio.leaves_step (k : Nat) (u : Trio) : u.leaves (k+1)≤2*u.leaves k := by
  induction k generalizing u with
  | zero =>
    by_cases h : u.Live
    · rw [leaves,leaves,leaves,leaves,ite_eq_left h]
      split <;> split <;> omega
    · rw [leaves_dead h]; omega
  | succ k ih =>
    have := ih (u.next 0)
    have := ih (u.next 1)
    rw [leaves,show u.leaves (k+1)=(u.next 0).leaves k+(u.next 1).leaves k by rfl]
    omega

theorem Trio.leaves_cost (k : Nat) (u : Trio) : (k+1)*u.leaves k ≤ u.cost k := by
  induction k with
  | zero => simp [cost]
  | succ k ih =>
    have h := Nat.mul_le_mul_left (k+1) (leaves_step k u)
    rw [Nat.mul_left_comm _ 2] at h
    rw [cost,Nat.succ_mul]
    omega

theorem Trio.cost_fund {H J k : Nat} {u : Trio} (h : u.Room H (k+6)) (hj : MergerBudget J) :
    20^H*u.cost k ≤ 2^k*u.fund H J := by
  induction k generalizing u with
  | zero =>
    by_cases hn : u.Live
    · have := fund_drop h hj hn
      rw [cost,leaves,ite_eq_left hn,Nat.mul_one,Nat.pow_zero,Nat.one_mul]
      omega
    · rw [cost_dead hn,Nat.mul_zero]; omega
  | succ k ih =>
    by_cases hn : u.Live
    · rw [show k.succ+6=k+6+1 by omega] at h
      have hv := fund_drop (h.mono (by omega : 6≤_)) hj hn
      have hs := Nat.mul_le_mul_left (2^k) hv
      rw [Nat.mul_add,Nat.mul_add,← Nat.mul_assoc (2^k) 2,← Nat.mul_assoc (2^k) 2,
        ← Nat.pow_succ,← Nat.add_one] at hs
      have := ih h.next.1
      have := ih h.next.2
      rw [cost_next,leaves,ite_eq_left hn,Nat.mul_one,Nat.mul_add,Nat.mul_add,
        Nat.mul_comm (20^H) (2^(k+1))]
      omega
    · rw [cost_dead hn,Nat.mul_zero]; omega


def Offset.initial (J : Nat) (s : Offset) :=
  972800+s.size+16*s.gap + 1000000*(J*2^J)

noncomputable def Trio.bound (J : Nat) (u : Trio) :=
  700*(64*(u.area+(u.width+reserve J)*u.sum (Offset.initial J))) + u.sum Offset.timer

theorem Trio.fund_le {H J : Nat} {u : Trio} (hb : u.Room H 6) (hj : MergerBudget J) :
    u.fund H J ≤ 20^H*u.bound J := by
  have h := hb.below
  have hv : u.visits H J ≤ 20^H*u.sum (Offset.initial J) := by
    unfold visits sum
    rw [Nat.mul_add,Nat.mul_add]
    exact Nat.add_le_add (Nat.add_le_add (u.a.visits_le (Nat.le_of_lt h.1) J)
      (u.b.visits_le (Nat.le_of_lt h.2.1) J)) (u.c.visits_le (Nat.le_of_lt h.2.2) J)
  have hf : u.stopped H J ≤
      20^H*(u.area+(u.width+reserve J)*u.sum (Offset.initial J)) := by
    apply Nat.le_trans (show u.stopped H J≤u.capital H J by unfold stopped; split <;> omega)
    rw [capital,backing,Nat.mul_add,Nat.mul_left_comm (20^H) (u.width+_)]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hv) _
  have h₁ := forecast_le hb hj
  have h₂ := Nat.mul_le_mul_left 64 hf
  rw [fund,bound,Nat.mul_add (20^H),Nat.mul_left_comm _ 700,Nat.mul_left_comm _ 64]
  rw [show 2^6=64 by rfl] at h₁
  omega

/-- The sum of the live proportions over all levels up to k
has one bound independent of k. -/
theorem Trio.first_merge {J : Nat} (hj : MergerBudget J) (u : Trio) (k : Nat) :
    u.cost k ≤ 2^k*u.bound J := by
  let H := u.width+k+6
  have hb : u.Room H (k+6) := by unfold Room H width sum; omega
  have h₁ := cost_fund hb hj
  have h₂ := Nat.mul_le_mul_left (2^k) (fund_le (hb.mono (by omega : 6≤_)) hj)
  rw [Nat.mul_left_comm (2^k) (20^H)] at h₂
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans h₁ h₂) (Nat.pow_pos (by decide))

end Collatz
