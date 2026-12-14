import Collatz.TripleVisits

/-!
# A nonnegative score that pays for close counts or middle moves

Stopped at a merged pair. The factor 20^H clears denominators
over any finite horizon.
-/
namespace Collatz

def reserve (J : Nat) := fluctuation J + nearFactor + 1

noncomputable def Trio.backing (H J : Nat) (u : Trio) :=
  (u.width+reserve J)*u.visits H J

theorem Trio.backing_drop {u : Trio} {H J : Nat} (hb : u.Below H)
    (hj : MergerBudget J) (hn : u.Live) :
    (u.next 0).backing H J + (u.next 1).backing H J +
      (u.width+1)*u.drop H J + nearFactor*u.drop H J ≤ 2*u.backing H J := by
  have hc := correlation hb hj hn
  have h := drop_eq hb hj hn
  have h₁ := congrArg (fun x => u.width*x) h
  have h₂ := congrArg (fun x => reserve J*x) h
  rw [Nat.mul_add,Nat.mul_left_comm _ 2] at h₁
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm _ 2,
      show reserve J*u.drop H J = fluctuation J*u.drop H J + nearFactor*u.drop H J + u.drop H J by
        rw [reserve,Nat.add_mul,Nat.add_mul,Nat.one_mul]] at h₂
  simp only [backing,Nat.add_mul,Nat.one_mul]
  omega

noncomputable def Trio.capital (H J : Nat) (u : Trio) :=
  20^H*u.area + u.backing H J

def Trio.Alarm (u : Trio) := u.Near ∨ u.Middle

theorem Trio.capital_drop {u : Trio} {H J : Nat} (hb : u.Below H)
    (hj : MergerBudget J) (hn : u.Live) :
    (u.next 0).capital H J + (u.next 1).capital H J ≤ 2*u.capital H J ∧
    (u.Alarm → (u.next 0).capital H J + (u.next 1).capital H J + 20^H ≤ 2*u.capital H J) := by
  have hd := backing_drop hb hj hn
  unfold capital
  by_cases ht : u.Tied
  · have h := Nat.mul_le_mul_left (20^H) u.area_change
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm _ 2,Nat.mul_left_comm _ 8,
      Nat.mul_comm _ (u.width+1)] at h
    have h₁ := Nat.mul_le_mul_left (u.width+1) (tie_drop hb hj hn ht)
    rw [Nat.mul_left_comm _ 50] at h₁
    have h₂ := near_drop hb hj hn (by unfold Tied at ht; unfold Near; omega)
    omega
  · have h := Nat.mul_le_mul_left (20^H) (u.area_mean ht).1
    rw [Nat.mul_add,Nat.mul_left_comm _ 2] at h
    refine ⟨by omega,?_⟩
    rintro (he|he)
    · have := near_drop hb hj hn he
      omega
    · have he' := congrArg (fun x => 20^H*x) ((u.area_mean ht).2 he)
      rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm _ 2,Nat.mul_comm _ 8] at he'
      omega

open scoped Classical

noncomputable def Trio.stopped (H J : Nat) (u : Trio) :=
  if u.Live then u.capital H J else 0

theorem Trio.stopped_drop {u : Trio} {H J : Nat} (hb : u.Below H) (hj : MergerBudget J) :
    (u.next 0).stopped H J + (u.next 1).stopped H J ≤ 2*u.stopped H J ∧
    (u.Live → u.Alarm →
      (u.next 0).stopped H J + (u.next 1).stopped H J + 20^H ≤ 2*u.stopped H J) := by
  by_cases h : u.Live
  · have hs (v : Trio) : v.stopped H J≤v.capital H J := by unfold stopped; split <;> omega
    have := hs (u.next 0)
    have := hs (u.next 1)
    have he := capital_drop hb hj h
    rw [show u.stopped H J = u.capital H J by simp [stopped,h]]
    exact ⟨by omega,fun _ ha => by have := he.2 ha; omega⟩
  · have hl : ¬ (u.next 0).Live := fun e => h (u.live_parent (.inl rfl) e)
    have hr : ¬ (u.next 1).Live := fun e => h (u.live_parent (.inr rfl) e)
    simp [stopped,h,hl,hr]

end Collatz
