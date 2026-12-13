import Collatz.Boundary

/-!
A finite check with two walls, n and An/B. At a node the original
integer is r+hq and the current height is y+aq. The whole half-line
of possible high quotients can often be discarded at once.
-/
namespace Collatz

def InRange (A B n y : Nat) : Prop := n ≤ y ∧ B*y ≤ A*n

def InBand (A B n y t : Nat) : Prop := ∀ i ≤ t, InRange A B n (orbit y i)

def outside (A B n y : Nat) : Nat → Bool
  | 0 => decide (y < n ∨ A*n < B*y)
  | j+1 => decide (y < n ∨ A*n < B*y) || outside A B n (step y) j

theorem band_tail {A B n y t : Nat} (h : InBand A B n y (t+1)) : InBand A B n (step y) t := by
  intro i hi
  rw [orbit, ← run_first]
  exact h _ (by omega)

theorem outside_sound {A B n y t : Nat} (h : outside A B n y t = true) : ¬ InBand A B n y t := by
  intro g
  have now : n ≤ y ∧ B*y ≤ A*n := g 0 (Nat.zero_le _)
  induction t generalizing y with
  | zero =>
    rw [outside] at h
    have := of_decide_eq_true h
    omega
  | succ t ih =>
    rw [outside, Bool.or_eq_true, decide_eq_true_eq] at h
    exact ih (h.resolve_left (by omega)) (band_tail g) ((band_tail g) 0 (by omega))

def bandCheck (A B extra : Nat) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, r, _, y, _ => decide (r ≤ 1) || outside A B r y extra
  | k+1, r, h, y, a =>
    decide ((y < r ∧ a ≤ h) ∨ (A*r < B*y ∧ A*h ≤ B*a)) ||
    (bandCheck A B extra k r (2*h) (step y) (3^(y%2)*a) &&
     bandCheck A B extra k (r+h) (2*h) (step (y+a)) (3^((y+a)%2)*a))

theorem band_prune {A B r h y a : Nat}
    (p : (y < r ∧ a ≤ h) ∨ (A*r < B*y ∧ A*h ≤ B*a)) (q : Nat) :
    ¬ InRange A B (r+h*q) (y+a*q) := by
  unfold InRange
  rcases p with ⟨l,g⟩|⟨l,g⟩
  · have := Nat.mul_le_mul_right q g
    omega
  · have e := Nat.mul_le_mul_right q g
    rw [Nat.mul_assoc, Nat.mul_assoc] at e
    rw [Nat.mul_add, Nat.mul_add]
    omega

theorem bandCheck_sound {A B extra k r h y a q : Nat}
    (hc : bandCheck A B extra k r h y a = true) (hq : q < 2^k) (hn : 1 < r+h*q) :
    ¬ InBand A B (r+h*q) (y+a*q) (k+extra) := by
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
    have now : InRange A B (r+h*q) (y+a*q) := g 0 (by omega)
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

theorem wide_certificate : bandCheck 13 4 9 64 0 1 0 1 = true := by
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

theorem large_certificate : bandCheck 1024 243 18 35 0 1 0 1 = true := by
  decide +kernel

theorem large_exit {n : Nat} (hn : 1 < n) (hl : n < 2^35) :
    ∃ j ≤ 53, orbit n j < n ∨ 1024*n < 243*orbit n j := by
  apply Classical.byContradiction
  intro bad
  have a := bandCheck_sound large_certificate hl (by simpa using hn)
  simp only [Nat.one_mul, Nat.zero_add] at a
  apply a
  intro j hj
  have b : ¬(orbit n j < n ∨ 1024*n < 243*orbit n j) := fun e => bad ⟨j,hj,e⟩
  unfold InRange
  omega

theorem four_exit {n : Nat} (hn : 1 < n) (hl : n < 2^35) :
    ∃ j ≤ 53, orbit n j < n ∨ 4*n < orbit n j := by
  obtain ⟨j,hj,h⟩ := large_exit hn hl
  exact ⟨j,hj,by omega⟩

end Collatz
