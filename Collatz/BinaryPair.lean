import Collatz.Affine

/-!
# A pair of affine labels over fresh binary digits

The two labels in a residue class are x and 3^k x + c. The variable x
still has odd stride. At each digit apply the ordinary even step once
and the ordinary odd step followed by its forced halving. Keep the
smaller slope first, interchanging the forms only at a tie.

This is the pair process used in Leen's synchronization estimate.
Here survival, absorption and all subsequent bounds use integers.
-/
namespace Collatz

structure Offset where
  gap : Nat
  delta : Int
  deriving DecidableEq

/-- The first label is even. -/
def Offset.left (s : Offset) : Offset :=
  if s.delta%2=0 then ⟨s.gap,s.delta/2⟩
  else ⟨s.gap+1,(3*s.delta+1)/2⟩

/-- The first label is odd. -/
def Offset.right (s : Offset) : Offset :=
  if s.delta%2=0 then ⟨s.gap,(3*s.delta+1-3^s.gap)/2⟩
  else if s.gap=0 then ⟨1,(1-3*s.delta)/2⟩
  else ⟨s.gap-1,(s.delta-3^(s.gap-1))/2⟩

def merged : Offset := ⟨0,0⟩

/-- The exact number of words still separated after t binary digits. -/
def survivors : Nat → Offset → Nat
  | 0, s => if s=merged then 0 else 1
  | t+1, s => survivors t s.left + survivors t s.right

theorem survivors_merged (t : Nat) : survivors t merged=0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [survivors,show merged.left=merged by rfl,show merged.right=merged by rfl,ih]

theorem survivors_le (t : Nat) (s : Offset) : survivors t s ≤ 2^t := by
  induction t generalizing s with
  | zero => simp [survivors]; split <;> omega
  | succ t ih =>
    rw [survivors,Nat.pow_succ]
    have := ih s.left
    have := ih s.right
    omega

/-- There is a finite word merging this state. -/
def CanMerge (s : Offset) : Prop := ∃ t, survivors t s < 2^t

theorem CanMerge.left {s : Offset} (h : CanMerge s.left) : CanMerge s := by
  obtain ⟨t,ht⟩ := h
  refine ⟨t+1,?_⟩
  rw [survivors,Nat.pow_succ]
  have := survivors_le t s.right
  omega

theorem CanMerge.right {s : Offset} (h : CanMerge s.right) : CanMerge s := by
  obtain ⟨t,ht⟩ := h
  refine ⟨t+1,?_⟩
  rw [survivors,Nat.pow_succ]
  have := survivors_le t s.left
  omega

/-- The words 001 and 101 absorb offsets 1 and -1. For any other
odd offset, 01 or 11 returns to gap zero with smaller magnitude. -/
theorem can_merge_zero (c : Int) : CanMerge ⟨0,c⟩ := by
  induction h : c.natAbs using Nat.strongRecOn generalizing c with
  | ind n ih =>
    by_cases he : c=0
    · subst c
      exact ⟨0,by decide⟩
    by_cases hu : c=1 ∨ c= -1
    · rcases hu with rfl|rfl <;> exact ⟨3,by decide⟩
    by_cases ho : c%2=0
    · apply CanMerge.left
      simp only [Offset.left,ho,ite_true]
      exact ih _ (by omega) _ rfl
    by_cases h₃ : c%4=3
    · apply CanMerge.left
      apply CanMerge.right
      have e : (Offset.left ⟨0,c⟩).right=⟨0,(3*c-1)/4⟩ := by
        simp [Offset.left,Offset.right,ho,show ((3*c+1)/2)%2≠0 by omega]
        omega
      rw [e]
      exact ih _ (by omega) _ rfl
    · apply CanMerge.right
      apply CanMerge.right
      have e : (Offset.right ⟨0,c⟩).right=⟨0,(-3*c-1)/4⟩ := by
        simp [Offset.right,ho,show ((1-3*c)/2)%2≠0 by omega]
        omega
      rw [e]
      exact ih _ (by omega) _ rfl

theorem survivors_grow (t : Nat) (s : Offset) :
    survivors (t+1) s ≤ 2*survivors t s := by
  induction t generalizing s with
  | zero =>
    by_cases h : s=merged
    · subst s; simp [survivors_merged]
    · simpa [show survivors 0 s=1 by simp [survivors,h]] using survivors_le 1 s
  | succ t ih =>
    rw [survivors,show survivors (t+1) s = survivors t s.left + survivors t s.right by rfl,Nat.mul_add]
    exact Nat.add_le_add (ih s.left) (ih s.right)

theorem merger_persists {s : Offset} {i j : Nat} (h : survivors i s < 2^i)
    (hij : i≤j) : survivors j s < 2^j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hij
  clear hij
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [← Nat.add_assoc]
    rw [Nat.pow_succ']
    exact Nat.lt_of_le_of_lt (survivors_grow _ _) (Nat.mul_lt_mul_of_pos_left ih (by decide))

theorem bounded_merger (B : Nat) :
    ∃ J, ∀ c : Int, c.natAbs≤B → survivors J ⟨0,c⟩ < 2^J := by
  induction B with
  | zero =>
    refine ⟨0,fun c hc => ?_⟩
    rw [show c=0 by omega]
    decide
  | succ B ih =>
    obtain ⟨J,hJ⟩ := ih
    obtain ⟨u,hu⟩ := can_merge_zero (B+1)
    obtain ⟨v,hv⟩ := can_merge_zero (-(B:Int)-1)
    refine ⟨J+u+v,fun c hc => ?_⟩
    by_cases he : c.natAbs≤B
    · exact merger_persists (hJ c he) (by omega)
    rcases (show c=(B:Int)+1 ∨ c= -(B:Int)-1 by omega) with rfl|rfl
    · exact merger_persists hu (by omega)
    · exact merger_persists hv (by omega)

/-- An integer multiple of the expected time spent separated up to J. -/
def budget : Nat → Offset → Nat
  | 0, _ => 0
  | j+1, s => 2 * (budget j s + survivors j s)

theorem budget_le (j : Nat) (s : Offset) : budget j s ≤ j*2^j := by
  induction j with
  | zero => simp [budget]
  | succ j ih =>
    rw [budget,Nat.pow_succ,← Nat.mul_assoc,Nat.succ_mul j]
    have := survivors_le j s
    omega

theorem budget_change (j : Nat) (s : Offset) :
    budget j s.left + budget j s.right + 2*2^j*survivors 0 s =
      2*budget j s + 2*survivors j s := by
  induction j with
  | zero => simp [budget]
  | succ j ih =>
    rw [budget,budget,budget,show survivors (j+1) s = survivors j s.left + survivors j s.right by rfl,Nat.pow_succ,
      ← Nat.mul_assoc, Nat.mul_right_comm (2*2^j) 2]
    omega

end Collatz
