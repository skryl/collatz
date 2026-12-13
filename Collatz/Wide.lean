import Collatz.Boundary

/-!
A finite check with two walls, n and 13n/4. At a node the original
integer is r+hq and the current height is y+aq. The whole half-line
of possible high quotients can often be discarded at once.
-/
namespace Collatz

def InRange (n y : Nat) : Prop := n ≤ y ∧ 4*y ≤ 13*n

def InBand (n y t : Nat) : Prop := ∀ i ≤ t, InRange n (orbit y i)

def outside (n y : Nat) : Nat → Bool
  | 0 => decide (y < n ∨ 13*n < 4*y)
  | j+1 => decide (y < n ∨ 13*n < 4*y) || outside n (step y) j

theorem band_tail {n y t : Nat} (h : InBand n y (t+1)) : InBand n (step y) t := by
  intro i hi
  rw [orbit, ← run_first]
  exact h _ (by omega)

theorem outside_sound {n y t : Nat} (h : outside n y t = true) : ¬ InBand n y t := by
  intro g
  have now : n ≤ y ∧ 4*y ≤ 13*n := g 0 (Nat.zero_le _)
  induction t generalizing y with
  | zero =>
    rw [outside] at h
    have := of_decide_eq_true h
    omega
  | succ t ih =>
    rw [outside, Bool.or_eq_true, decide_eq_true_eq] at h
    exact ih (h.resolve_left (by omega)) (band_tail g) ((band_tail g) 0 (by omega))

def bandCheck (extra : Nat) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, r, _, y, _ => decide (r ≤ 1) || outside r y extra
  | k+1, r, h, y, a =>
    decide ((y < r ∧ a ≤ h) ∨ (13*r < 4*y ∧ 13*h ≤ 4*a)) ||
    (bandCheck extra k r (2*h) (step y) (3^(y%2)*a) &&
     bandCheck extra k (r+h) (2*h) (step (y+a)) (3^((y+a)%2)*a))

theorem band_prune {r h y a : Nat}
    (p : (y < r ∧ a ≤ h) ∨ (13*r < 4*y ∧ 13*h ≤ 4*a)) (q : Nat) :
    ¬ InRange (r+h*q) (y+a*q) := by
  unfold InRange
  rcases p with ⟨l,g⟩|⟨l,g⟩
  · have := Nat.mul_le_mul_right q g
    omega
  · have e := Nat.mul_le_mul_right q g
    rw [Nat.mul_assoc, Nat.mul_assoc] at e
    rw [Nat.mul_add, Nat.mul_add]
    omega

theorem bandCheck_sound {extra k r h y a q : Nat}
    (hc : bandCheck extra k r h y a = true) (hq : q < 2^k) (hn : 1 < r+h*q) :
    ¬ InBand (r+h*q) (y+a*q) (k+extra) := by
  induction k generalizing r h y a q with
  | zero =>
    have : q = 0 := by omega
    subst q
    simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add] at hn ⊢
    rw [bandCheck, Bool.or_eq_true, decide_eq_true_eq] at hc
    exact outside_sound (hc.resolve_left (by omega))
  | succ k ih =>
    rw [bandCheck, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at hc
    intro g
    have now : InRange (r+h*q) (y+a*q) := g 0 (by omega)
    have c := hc.resolve_left (fun p => band_prune p q now)
    rw [Nat.succ_add] at g
    have u := band_tail g
    rw [Nat.two_pow_succ] at hq
    have p : q/2 < 2^k := by omega
    rcases (show q = 2*(q/2) ∨ q = 1+2*(q/2) by omega) with e|e
    · have f : r+h*q = r+(2*h)*(q/2) := by
        conv => lhs; rw [e]
        ac_rfl
      have t : y+a*q = y+2*(a*(q/2)) := by
        conv => lhs; rw [e]
        ac_rfl
      rw [f] at hn
      rw [f,t,step_lift,← Nat.mul_assoc] at u
      exact ih c.1 p hn u
    · have f : r+h*q = (r+h)+(2*h)*(q/2) := by
        conv => lhs; rw [e,Nat.mul_add,Nat.mul_one]
        ac_rfl
      have t : y+a*q = (y+a)+2*(a*(q/2)) := by
        conv => lhs; rw [e,Nat.mul_add,Nat.mul_one]
        ac_rfl
      rw [f] at hn
      rw [f,t,step_lift,← Nat.mul_assoc] at u
      exact ih c.2 p hn u

theorem wide_certificate : bandCheck 9 64 0 1 0 1 = true := by
  decide +kernel

theorem wide_exit {n : Nat} (hn : 1 < n) (hl : n < 2^64) :
    ∃ j ≤ 73, orbit n j < n ∨ 13*n < 4*orbit n j := by
  apply Classical.byContradiction
  intro bad
  have a := bandCheck_sound wide_certificate hl (by simpa using hn)
  simp only [Nat.one_mul, Nat.zero_add] at a
  apply a
  intro j hj
  have b : ¬(orbit n j < n ∨ 13*n < 4*orbit n j) := fun e => bad ⟨j,hj,e⟩
  unfold InRange
  omega

end Collatz
