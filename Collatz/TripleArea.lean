import Collatz.TripleTree

/-!
# The product of the two gaps between ordered counts

For counts p ≤ q ≤ r the three pair distances are q-p, r-q,
r-p. Write D for their sum. Then D² minus twice the sum of
their squares is 4(q-p)(r-q), independent of the ordering.

Away from ties this quantity is superharmonic. It decreases
strictly in mean if the middle count alone has a different bit.
-/
namespace Collatz

def Offset.move (s : Offset) : Nat := if s.delta%2=0 then 0 else 1

theorem Offset.move_le (s : Offset) : s.move≤1 := by unfold move; split <;> decide

theorem Offset.move_gap (s : Offset) :
    s.left.gap ≤ s.gap+s.move ∧ s.gap ≤ s.left.gap+s.move ∧
    s.right.gap ≤ s.gap+s.move ∧ s.gap ≤ s.right.gap+s.move := by
  by_cases he : s.delta%2=0
  · simp [left,right,move,he]
  · rw [move,ite_eq_right he]
    exact s.gap_step

theorem Offset.gap_mean (s : Offset) (hk : 0<s.gap) :
    s.left.gap+s.right.gap=2*s.gap := by
  by_cases he : s.delta%2=0
  · simp [left,right,he]; omega
  · simp [left,right,he,Nat.ne_of_gt hk]; omega

theorem Offset.gap_square (s : Offset) :
    s.left.gap^2+s.right.gap^2=2*(s.gap^2)+2*s.move := by
  by_cases he : s.delta%2=0
  · simp [left,right,move,he]; omega
  by_cases hk : s.gap=0
  · simp [left,right,move,he,hk]
  · obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hk
    simp [left,right,move,he,hk]
    grind

theorem SplitPair.move_gap {s l r : Offset} (h : SplitPair s l r) :
    l.gap ≤ s.gap+s.move ∧ s.gap ≤ l.gap+s.move ∧
    r.gap ≤ s.gap+s.move ∧ s.gap ≤ r.gap+s.move := by
  have := s.move_gap
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

theorem Paired.move {s : Offset} {x y : Lane} (h : Paired s x y) (i : Nat) :
    s.move = if x.bit i=y.bit i then 0 else 1 := by
  simp only [Offset.move,h.parity i]

def Trio.width (u : Trio) := u.sum Offset.gap
def Trio.moves (u : Trio) := u.sum Offset.move
def Trio.squares (u : Trio) := u.sum (fun s => s.gap^2)
def Trio.area (u : Trio) := u.width^2 - 2*u.squares
def Trio.Tied (u : Trio) := u.a.gap=0 ∨ u.b.gap=0 ∨ u.c.gap=0
def Trio.Near (u : Trio) := u.a.gap≤6 ∨ u.b.gap≤6 ∨ u.c.gap≤6
def Trio.Middle (u : Trio) := u.moves=2 ∧ (u.next 0).width=u.width

theorem Trio.moves_eq (u : Trio) : u.moves=0 ∨ u.moves=2 := by
  simp only [moves,sum,u.xy.move 0,u.yz.move 0,u.zx.move 0,Lane.bit]
  rcases Nat.mod_two_eq_zero_or_one (u.x.f 0) with hx|hx <;>
    rcases Nat.mod_two_eq_zero_or_one (u.y.f 0) with hy|hy <;>
    rcases Nat.mod_two_eq_zero_or_one (u.z.f 0) with hz|hz <;> simp [hx,hy,hz]

theorem Trio.area_eq (u : Trio) :
    u.area + 2*u.squares = u.width^2 := by
  have ha := u.xy.gap
  have hb := u.yz.gap
  have hc := u.zx.gap
  have h₁ : 2*u.a.gap ≤ u.width := by unfold width sum; omega
  have h₂ : 2*u.b.gap ≤ u.width := by unfold width sum; omega
  have h₃ : 2*u.c.gap ≤ u.width := by unfold width sum; omega
  have e (s : Offset) (h : 2*s.gap≤u.width) :
      2*s.gap^2 ≤ u.width*s.gap := by
    rw [Nat.pow_two,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ h
  apply Nat.sub_add_cancel
  have h := Nat.add_le_add (Nat.add_le_add (e _ h₁) (e _ h₂)) (e _ h₃)
  rw [← Nat.mul_add,← Nat.mul_add,← Nat.mul_add,← Nat.mul_add] at h
  rw [Nat.pow_two]
  exact h

theorem Trio.width_change (u : Trio) :
    (u.next 0).width≤u.width+u.moves ∧ u.width≤(u.next 0).width+u.moves ∧
    (u.next 1).width≤u.width+u.moves ∧ u.width≤(u.next 1).width+u.moves := by
  have := u.split.1.move_gap
  have := u.split.2.1.move_gap
  have := u.split.2.2.move_gap
  unfold width moves sum
  omega

theorem Trio.width_mean (u : Trio) (h : ¬u.Tied) :
    (u.next 0).width + (u.next 1).width = 2*u.width := by
  unfold Tied at h
  unfold width
  rw [u.sum_next]
  simp only [sum,Offset.gap_mean u.a (by omega),Offset.gap_mean u.b (by omega),
    Offset.gap_mean u.c (by omega)]
  omega

theorem Trio.squares_next (u : Trio) :
    (u.next 0).squares + (u.next 1).squares = 2*u.squares+2*u.moves := by
  unfold squares
  rw [u.sum_next]
  simp only [sum,moves,Offset.gap_square]
  omega

private theorem flank_squares {x y d : Nat} (h : x+y=2*d)
    (hx : x≤d+2) (hy : y≤d+2) :
    x^2+y^2 ≤ 2*d^2+8 := by
  obtain ⟨k,hk,he⟩ : ∃ k : Nat, k≤2 ∧ (x+k=d ∨ x=d+k) := by
    by_cases h : x≤d
    · exact ⟨d-x,by omega,.inl (by omega)⟩
    · exact ⟨x-d,by omega,.inr (by omega)⟩
  have hs : x^2+y^2 = 2*d^2+2*k^2 := by rcases he with e|e <;> grind
  rw [hs]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hk 2)) _

theorem Trio.area_mean (u : Trio) (h : ¬u.Tied) :
    (u.next 0).area + (u.next 1).area ≤ 2*u.area ∧
    (u.Middle → (u.next 0).area + (u.next 1).area + 8 = 2*u.area) := by
  have := u.area_eq
  have := (u.next 0).area_eq
  have := (u.next 1).area_eq
  have := u.squares_next
  have he := u.width_mean h
  have hc := u.width_change
  constructor
  · rcases u.moves_eq with e|e
    · have h₁ := congrArg (·^2) (show (u.next 0).width=u.width by omega)
      have h₂ := congrArg (·^2) (show (u.next 1).width=u.width by omega)
      omega
    · have := flank_squares he (by omega) (by omega)
      omega
  · rintro ⟨e,h₁⟩
    have h₂ := congrArg (·^2) (show (u.next 1).width=u.width by omega)
    have h₃ := congrArg (·^2) h₁
    omega

theorem Trio.area_change (u : Trio) :
    (u.next 0).area + (u.next 1).area ≤ 2*u.area+8*(u.width+1) := by
  have := u.area_eq
  have := (u.next 0).area_eq
  have := (u.next 1).area_eq
  have := u.squares_next
  have h := u.width_change
  have := u.moves_eq
  have e : (u.width+2)^2=u.width^2+4*u.width+4 := by grind
  have h₁ := Nat.pow_le_pow_left (show (u.next 0).width≤u.width+2 by omega) 2
  have h₂ := Nat.pow_le_pow_left (show (u.next 1).width≤u.width+2 by omega) 2
  omega

end Collatz
