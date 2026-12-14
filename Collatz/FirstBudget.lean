import Collatz.DeepDelay
import Collatz.OrderedLanes

/-!
# A finite expected budget for the first merge of three lanes

Combine the time charge with the stopped score over the next
six levels. A node with no charge from those levels can have
moving gaps only in the presence of a deep hold.
-/
namespace Collatz
open scoped Classical

def Trio.Room (H k : Nat) (u : Trio) :=
  u.a.gap+k≤H ∧ u.b.gap+k≤H ∧ u.c.gap+k≤H

theorem Trio.Room.below {u : Trio} {H k : Nat} (h : u.Room H (k+1)) : u.Below H := by
  unfold Room at h
  unfold Below
  omega

theorem Trio.Room.next {u : Trio} {H k : Nat} (h : u.Room H (k+1)) :
    (u.next 0).Room H k ∧ (u.next 1).Room H k := by
  have := u.split.1.step
  have := u.split.2.1.step
  have := u.split.2.2.step
  unfold Room at *
  omega

theorem Trio.Room.mono {u : Trio} {H j k : Nat} (h : u.Room H k) (e : j≤k) : u.Room H j := by
  unfold Room at *
  omega

noncomputable def Trio.forecast (H J : Nat) : Nat → Trio → Nat
  | 0, _ => 0
  | k+1, u => u.stopped H J + (u.next 0).forecast H J k + (u.next 1).forecast H J k

theorem Trio.forecast_le {H J k : Nat} {u : Trio} (h : u.Room H k) (hj : MergerBudget J) :
    u.forecast H J k + u.stopped H J ≤ 2^k * u.stopped H J := by
  induction k generalizing u with
  | zero => simp [forecast]
  | succ k ih =>
    have h₁ := ih h.next.1
    have h₂ := ih h.next.2
    obtain ⟨n,hn⟩ : ∃ n, 2^k=n+1 :=
      ⟨2^k-1,by have := Nat.two_pow_pos k; omega⟩
    have he := Nat.mul_le_mul_left n (stopped_drop h.below hj).1
    rw [Nat.mul_add,Nat.mul_left_comm _ 2] at he
    rw [hn,Nat.succ_mul] at h₁ h₂
    rw [forecast,Nat.pow_succ',Nat.mul_assoc,hn,Nat.succ_mul n]
    omega

theorem Trio.forecast_drop {H J k : Nat} {u : Trio} (h : u.Room H k) (hj : MergerBudget J) :
    (u.next 0).forecast H J k + (u.next 1).forecast H J k ≤ 2*u.forecast H J k ∧
    (u.Live → ¬ u.Silent k →
      (u.next 0).forecast H J k + (u.next 1).forecast H J k + 20^H ≤ 2*u.forecast H J k) := by
  induction k generalizing u with
  | zero => simp [forecast,Silent]
  | succ k ih =>
    obtain ⟨hl,hl'⟩ := ih h.next.1
    obtain ⟨hr,hr'⟩ := ih h.next.2
    obtain ⟨hs,hs'⟩ := stopped_drop h.below hj
    rw [forecast,forecast,forecast]
    refine ⟨by omega,fun hn he => ?_⟩
    by_cases ha : u.Alarm
    · have := hs' hn ha; omega
    have hb : ¬u.Near := fun e => ha (.inl e)
    have h₁ := u.split.1.move_gap
    have h₂ := u.split.2.1.move_gap
    have h₃ := u.split.2.2.move_gap
    have h₄ := u.a.move_le
    have h₅ := u.b.move_le
    have h₆ := u.c.move_le
    have hne (s : Offset) (e : 0<s.gap) : s≠merged := by
      intro g; subst s; exact Nat.lt_irrefl 0 e
    unfold Near at hb
    by_cases e : (u.next 0).Silent k
    · have en : ¬ (u.next 1).Silent k := fun g => he (by rw [Silent]; exact ⟨ha,e,g⟩)
      have := hr' ⟨hne _ (by omega),hne _ (by omega),hne _ (by omega)⟩ en
      omega
    · have := hl' ⟨hne _ (by omega),hne _ (by omega),hne _ (by omega)⟩ e
      omega

theorem Trio.timer_step (u : Trio) :
    (u.next 0).sum Offset.timer + (u.next 1).sum Offset.timer + 2 ≤ 2*u.sum Offset.timer+700 := by
  have := u.a.timer_bound
  have := u.b.timer_bound
  have := u.c.timer_bound
  have := u.moves_eq
  rw [u.sum_next]
  simp only [sum,moves] at *
  omega

theorem Trio.timer_silent {u : Trio} (h : u.Silent 6) :
    (u.next 0).sum Offset.timer + (u.next 1).sum Offset.timer + 2 ≤ 2*u.sum Offset.timer := by
  have hn : ¬u.Near := by rw [Silent] at h; exact fun e => h.1 (.inl e)
  unfold Near at hn
  have := u.a.timer_drop (by omega)
  have := u.b.timer_drop (by omega)
  have := u.c.timer_drop (by omega)
  rw [u.sum_next]
  simp only [sum]
  rcases u.moves_eq with hm|hm
  · unfold moves sum at hm
    omega
  · have he := silent_deep h hm
    unfold moves sum at hm
    rcases he with e|e|e
    · have h₁ : u.a.deepMark=1 := by simp [Offset.deepMark,e]
      omega
    · have h₁ : u.b.deepMark=1 := by simp [Offset.deepMark,e]
      omega
    · have h₁ : u.c.deepMark=1 := by simp [Offset.deepMark,e]
      omega

noncomputable def Trio.fund (H J : Nat) (u : Trio) :=
  700*u.forecast H J 6 + 20^H*u.sum Offset.timer

theorem Trio.fund_drop {H J : Nat} {u : Trio} (h : u.Room H 6) (hj : MergerBudget J)
    (hn : u.Live) :
    (u.next 0).fund H J + (u.next 1).fund H J + 2*20^H ≤ 2*u.fund H J := by
  obtain ⟨ha,hb⟩ := forecast_drop h hj
  unfold fund
  by_cases hs : u.Silent 6
  · have ht := Nat.mul_le_mul_left (20^H) (timer_silent hs)
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm _ 2,Nat.mul_comm _ 2] at ht
    omega
  · have ht := Nat.mul_le_mul_left (20^H) u.timer_step
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_add (20^H) (2*_),
      Nat.mul_left_comm _ 2,Nat.mul_comm _ 2,Nat.mul_comm _ 700] at ht
    have := hb hn hs
    omega

end Collatz
