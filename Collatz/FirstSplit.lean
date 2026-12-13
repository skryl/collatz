import Collatz.InverseCounts

/-!
# Exactly where the two inverse branch sizes first separate

Question of Sébastien Palcoux, MathOverflow 288807. The two branches
are at 2n and (2n-1)/3, with n = 2 mod 3. All but one contribution
cancel at their first differing level. The exceptional contribution
comes from always taking the odd predecessor after the first level.
-/
namespace Collatz

/-- The base-three order, with value zero at the unused input zero. -/
def order3 (n : Nat) : Nat :=
  if h : 0<n ∧ n%3=0 then order3 (n/3) + 1 else 0
termination_by n
decreasing_by omega

theorem order3_spec {n : Nat} (h : 0<n) :
    ∃ u : Nat, u%3≠0 ∧ n=3^(order3 n)*u := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hd : n%3=0
    · obtain ⟨u,hu,he⟩ := ih (n/3) (by omega) (by omega)
      refine ⟨u,hu,?_⟩
      rw [order3,dite_eq_left ⟨h,hd⟩,Nat.pow_succ',Nat.mul_assoc,← he]
      omega
    · exact ⟨n,hd,by rw [order3,dite_eq_right (by omega),Nat.pow_zero,Nat.one_mul]⟩

theorem order3_power (k : Nat) : order3 (3^k)=k := by
  induction k with
  | zero => rw [Nat.pow_zero,order3,dite_eq_right (by decide)]
  | succ k ih =>
    have hp : 0<3^k := Nat.pow_pos (by decide)
    rw [Nat.pow_succ,order3,dite_eq_left (by omega),Nat.mul_div_cancel _ (by decide),ih]

/-- At the first level where a difference can be seen, the larger
target has one extra inverse image. -/
theorem level_break {k u x y : Nat} (hu : u%3≠0)
    (hx : x+1=3^k*u) (hy : y+1=3*(x+1)) :
    levelSize (k+1) y = levelSize (k+1) x + 1 := by
  induction k generalizing u x y with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul] at hx
    rw [level_fork (by omega : y%3=2), level_single (by omega : x%3≠2)]
    rfl
  | succ k ih =>
    have he : 2*y=2*x+3^(k+1)*(4*u) := by
      rw [Nat.mul_left_comm (3^(k+1)) 4,← hx]
      omega
    have hsame := level_period (k+1) (2*x) (4*u)
    rw [← he] at hsame
    rw [Nat.pow_succ',Nat.mul_assoc] at hx
    have hodd : oddChild x+1=3^k*(2*u) := by
      rw [Nat.mul_left_comm (3^k) 2]
      unfold oddChild
      omega
    have hn : oddChild y+1=3*(oddChild x+1) := by
      unfold oddChild
      omega
    have ht := ih (by omega : (2*u)%3≠0) hodd hn
    rw [level_fork (by omega : y%3=2),level_fork (by omega : x%3=2),hsame,ht,Nat.add_assoc]

def FirstSplit (n k : Nat) : Prop :=
  0<k ∧ (∀ i, i<k → levelSize i (2*n)=levelSize i (oddChild n)) ∧
    levelSize k (2*n) ≠ levelSize k (oddChild n)

theorem FirstSplit.unique {n k j : Nat} (h : FirstSplit n k) (g : FirstSplit n j) : k=j := by
  exact Nat.le_antisymm (Nat.le_of_not_gt (fun e => g.2.2 (h.2.1 j e)))
    (Nat.le_of_not_gt (fun e => h.2.2 (g.2.1 k e)))

theorem split_at_one {n : Nat} (h : n%9=8) :
    FirstSplit n 1 ∧ levelSize 1 (oddChild n) = levelSize 1 (2*n)+1 := by
  have he : levelSize 1 (oddChild n) = levelSize 1 (2*n)+1 := by
    rw [level_fork (by unfold oddChild; omega : oddChild n%3=2),level_single (by omega : 2*n%3≠2)]
    rfl
  refine ⟨⟨by decide,?_,by omega⟩,he⟩
  intro i hi
  rw [show i=0 by omega]
  rfl

theorem split_after_one {n k u : Nat} (h : n%3=2) (h₈ : n%9≠8)
    (hu : u%3≠0) (hv : 4*n+1=3^(k+1)*u) :
    FirstSplit n (k+2) ∧ levelSize (k+2) (2*n) = levelSize (k+2) (oddChild n)+1 := by
  rw [Nat.pow_succ',Nat.mul_assoc] at hv
  have hl : 2*n%3≠2 := by omega
  have hr : oddChild n%3≠2 := by unfold oddChild; omega
  have hx : 2*oddChild n+1=3^k*u := by unfold oddChild; omega
  have hy : 2*(2*n)+1=3*(2*oddChild n+1) := by unfold oddChild; omega
  have he : levelSize (k+2) (2*n) = levelSize (k+2) (oddChild n)+1 := by
    rw [level_single hl,level_single hr]
    exact level_break hu hx hy
  refine ⟨⟨by omega,?_,by omega⟩,he⟩
  intro i hi
  cases i with
  | zero => rfl
  | succ i =>
    rw [level_single hl,level_single hr]
    apply level_agreement (k := k) (a := 2*u) _ (by omega)
    rw [Nat.mul_left_comm (3^k) 2,← hx]
    omega

/-- The least positive distinguishing level for any fork. -/
def splitDepth (n : Nat) : Nat :=
  if n%9=8 then 1 else order3 (4*n+1)+1

theorem first_split {n : Nat} (h : n%3=2) : FirstSplit n (splitDepth n) ∧
    (if n%9=8 then
      levelSize (splitDepth n) (oddChild n) = levelSize (splitDepth n) (2*n)+1
    else levelSize (splitDepth n) (2*n) = levelSize (splitDepth n) (oddChild n)+1) := by
  by_cases he : n%9=8
  · rw [splitDepth,ite_eq_left he,ite_eq_left he]
    exact split_at_one he
  · obtain ⟨u,hu,heq⟩ := order3_spec (by omega : 0<4*n+1)
    have hp : order3 (4*n+1)≠0 := by
      intro hz
      rw [hz,Nat.pow_zero,Nat.one_mul] at heq
      omega
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hp
    rw [← Nat.add_one] at hk
    rw [hk] at heq
    rw [splitDepth,ite_eq_right he,ite_eq_right he,hk]
    exact split_after_one h he hu heq

theorem inverse_branches_differ {n : Nat} (h : n%3=2) :
    ∃ k, 0<k ∧ levelSize k (2*n) ≠ levelSize k ((2*n-1)/3) :=
  ⟨splitDepth n,(first_split h).1.1,(first_split h).1.2.2⟩

end Collatz
