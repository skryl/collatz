import Collatz.BinaryPrefix

/-!
# The number of distinct inverse images at a fixed level

For the question of Palcoux (MathOverflow 288807), the clock is the
shortcut that combines every odd arrow with the forced halving.
Both arrows are in the original unordered triple. The children of x
are 2x and, when x = 2 mod 3, (2x-1)/3.

We explicitly prove that the count is a cardinality of a set, even
at a periodic vertex where different levels can intersect.
-/
namespace Collatz

def oddChild (x : Nat) := (2*x-1)/3

theorem short_inverse_iff (x y : Nat) :
    short y=x ↔ y=2*x ∨ x%3=2 ∧ y=oddChild x := by
  unfold short oddChild
  split <;> omega

def inverseLevel : Nat → Nat → List Nat
  | 0, x => [x]
  | k+1, x => inverseLevel k (2*x) ++
      if x%3=2 then inverseLevel k (oddChild x) else []

theorem mem_inverseLevel (k x y : Nat) : y∈inverseLevel k x ↔ digitEnd k y=x := by
  induction k generalizing x with
  | zero => simp [inverseLevel,digitEnd]
  | succ k ih =>
    rw [inverseLevel,List.mem_append,digitEnd,short_inverse_iff,ih]
    split <;> simp_all

theorem inverse_distinct (k x : Nat) : (inverseLevel k x).Nodup := by
  induction k generalizing x with
  | zero => simp [inverseLevel]
  | succ k ih =>
    rw [inverseLevel]
    split
    · refine List.nodup_append.mpr ⟨ih _,ih _,?_⟩
      rintro y hy z hz rfl
      rw [mem_inverseLevel] at hy hz
      unfold oddChild at hz
      omega
    · simpa using ih (2*x)

def levelSize (k x : Nat) := (inverseLevel k x).length

/-- Every duplicate-free list of precisely the inverse images has
the same length. The order of the two subtrees is immaterial. -/
theorem levelSize_card {k x : Nat} {ys : List Nat} (hn : ys.Nodup)
    (h : ∀ y, y∈ys ↔ digitEnd k y=x) : ys.length=levelSize k x :=
  Nat.le_antisymm
    (hn.length_le_of_subset (fun y hy => (mem_inverseLevel k x y).mpr ((h y).mp hy)))
    ((inverse_distinct k x).length_le_of_subset (fun y hy => (h y).mpr ((mem_inverseLevel k x y).mp hy)))

theorem level_zero (x : Nat) : levelSize 0 x=1 := rfl

theorem level_step (k x : Nat) :
    levelSize (k+1) x = levelSize k (2*x) +
      if x%3=2 then levelSize k (oddChild x) else 0 := by
  unfold levelSize
  rw [inverseLevel,List.length_append]
  split <;> simp

theorem level_single {x : Nat} (h : x%3≠2) (k : Nat) :
    levelSize (k+1) x=levelSize k (2*x) := by
  rw [level_step,ite_eq_right h,Nat.add_zero]

theorem level_fork {x : Nat} (h : x%3=2) (k : Nat) :
    levelSize (k+1) x=levelSize k (2*x)+levelSize k (oddChild x) := by
  rw [level_step,ite_eq_left h]

/-- The entire kth level count is periodic modulo 3^k. -/
theorem level_period (k x a : Nat) : levelSize k (x+3^k*a)=levelSize k x := by
  induction k generalizing x a with
  | zero => rfl
  | succ k ih =>
    rw [Nat.pow_succ',Nat.mul_assoc 3]
    have he : 2*(x+3*(3^k*a))=2*x+3^k*(6*a) := by grind
    by_cases h : x%3=2
    · have ho : oddChild (x+3*(3^k*a)) = oddChild x+3^k*(2*a) := by
        rw [Nat.mul_left_comm (3^k) 2]
        unfold oddChild
        omega
      rw [level_fork (by omega : (x+3*(3^k*a))%3=2),level_fork h,he,ho,ih,ih]
    · rw [level_single (by omega : (x+3*(3^k*a))%3≠2),level_single h,he,ih]

theorem level_agreement {x y k a : Nat} (he : y=x+3^k*a) {i : Nat} (h : i≤k) :
    levelSize i y = levelSize i x := by
  rw [he,← Nat.add_sub_of_le h,Nat.pow_add,Nat.mul_assoc,level_period]

end Collatz
