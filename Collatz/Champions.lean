import Collatz.FirstSplit
import Collatz.PowerGrid

/-!
# All records for the first distinguishing level

Use the score α of MathOverflow question 288807. At a vertex with
two children it is one plus the least separating level, otherwise
one. The record list in the question starts at 2, omitting the
vacuous record at the least natural number.
-/
namespace Collatz

def splitScore (n : Nat) : Nat := if n%3=2 then splitDepth n+1 else 1

def Champion (n : Nat) : Prop := 2≤n ∧ ∀ m, m<n → splitScore m < splitScore n

def palcoux (r : Nat) := (9^r-1)/4

theorem palcoux_zero : palcoux 0=0 := rfl

theorem palcoux_identity (r : Nat) : 4*palcoux r+1 = 9^r := by
  have h : 9^r%4=1 := by
    induction r with
    | zero => rfl
    | succ r ih => rw [Nat.pow_succ]; omega
  unfold palcoux
  have hp : 0<9^r := Nat.pow_pos (by decide)
  omega

theorem palcoux_next (r : Nat) : palcoux (r+1)=9*palcoux r+2 := by
  have := palcoux_identity r
  have h := palcoux_identity (r+1)
  rw [Nat.pow_succ] at h
  omega

theorem palcoux_grows (r : Nat) : r≤palcoux r := by
  induction r with
  | zero => omega
  | succ r ih => rw [palcoux_next]; omega

theorem palcoux_score {r : Nat} (hr : 0<r) : splitScore (palcoux r)=2*r+2 := by
  have he : palcoux r%9=2 := by
    cases r with
    | zero => omega
    | succ i => rw [palcoux_next]; omega
  have hg : (9:Nat)^r=3^(2*r) := by rw [Nat.pow_mul]
  rw [splitScore,ite_eq_left (by omega : palcoux r%3=2),splitDepth,
    ite_eq_right (by omega : palcoux r%9≠8),palcoux_identity,hg,order3_power]

theorem order3_power_dvd {n : Nat} (hn : 0<n) {k : Nat} :
    k≤order3 n ↔ 3^k ∣ n := by
  constructor
  · intro h
    obtain ⟨u,_,hu⟩ := order3_spec hn
    exact ⟨3^(order3 n-k)*u,by rw [← Nat.mul_assoc,← Nat.pow_add,Nat.add_sub_of_le h]; exact hu⟩
  · rintro ⟨u,hu⟩
    induction k generalizing n with
    | zero => omega
    | succ k ih =>
      rw [Nat.pow_succ',Nat.mul_assoc] at hu
      have e : n/3=3^k*u := by omega
      have g := ih (n := n/3) (by omega) e
      rw [order3,dite_eq_left (by omega)]
      omega

/-- This describes every high score by one congruence, not just
the strict records. -/
theorem high_score_iff {k : Nat} (hk : 2≤k) (n : Nat) :
    k+2≤splitScore n ↔ 3^k ∣ 4*n+1 := by
  have hx := order3_power_dvd (k := k) (by omega : 0<4*n+1)
  constructor
  · intro h
    apply hx.mp
    unfold splitScore splitDepth at h
    split at h
    · split at h <;> omega
    · omega
  · intro h
    have h₂ : 9 ∣ 4*n+1 := (order3_power_dvd (k := 2) (by omega : 0<4*n+1)).mp
      (Nat.le_trans hk (hx.mpr h))
    have := hx.mpr h
    rw [splitScore,ite_eq_left (by omega : n%3=2),splitDepth,ite_eq_right (by omega : n%9≠8)]
    omega

/-- A record cannot intervene between the even and the next odd
exponent. A positive multiple of 3·9^r congruent to 1 modulo 4
is at least 9·9^r. -/
theorem before_next {n r : Nat} (hn : n<palcoux (r+1)) : splitScore n ≤ 2*r+2 := by
  have h₀ : order3 (4*n+1)≤2*r := by
    apply Nat.le_of_not_gt
    intro h
    obtain ⟨u,hu⟩ := (order3_power_dvd (k := 2*r+1) (by omega : 0<4*n+1)).mp h
    rw [Nat.pow_succ',Nat.pow_mul 3 2,show 3^2=9 by rfl] at hu
    have h₁ := palcoux_identity r
    have h₂ := palcoux_identity (r+1)
    rw [Nat.pow_succ] at h₂
    have h₃ : u<3 := by
      apply Nat.lt_of_mul_lt_mul_left (a := 3*9^r)
      omega
    rcases (show u=0 ∨ u=1 ∨ u=2 by omega) with rfl|rfl|rfl <;> omega
  unfold splitScore splitDepth
  split
  · split <;> omega
  · omega

theorem palcoux_champion {r : Nat} (hr : 0<r) : Champion (palcoux r) := by
  cases r with
  | zero => omega
  | succ r =>
    refine ⟨by rw [palcoux_next]; omega,fun m hm => ?_⟩
    rw [palcoux_score hr]
    have := before_next hm
    omega

theorem champion_iff (n : Nat) : Champion n ↔ ∃ r : Nat, 0<r ∧ n=palcoux r := by
  constructor
  · rintro ⟨hn,h⟩
    obtain ⟨r,_,hl,hu⟩ := crossing (P := fun i => n<palcoux i)
      (by rw [palcoux_zero]; omega)
      (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (palcoux_grows (n+1)))
    have hr : 0<r := by
      by_cases he : r=0
      · rw [he,palcoux_next,palcoux_zero] at hu; omega
      · omega
    refine ⟨r,hr,?_⟩
    have hh := before_next hu
    have hp := palcoux_score hr
    exact Nat.le_antisymm (Nat.le_of_not_gt (fun e => by have := h _ e; omega)) (Nat.le_of_not_gt hl)
  · rintro ⟨r,hr,rfl⟩
    exact palcoux_champion hr

end Collatz
