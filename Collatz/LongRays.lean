import Collatz.Isolation

/-!
# A lower bound on the radius needed to read labels

High above an odd multiple of three, every available move is a
scaling by a power of two. Looking to a fixed radius cannot detect
the location along such a ray.
-/
namespace Collatz

private theorem ray_move (p : Move) {a : Nat} (ha : a%3=0) (c : Nat) :
    p.eval (2*(c*a)) = c*p.eval (2*a) ∧ (p.eval (2*a))%3=0 := by
  cases p with
  | stay =>
    simp only [Move.eval]
    exact ⟨by ac_rfl,by omega⟩
  | even =>
    simp only [Move.eval]
    exact ⟨by ac_rfl,by omega⟩
  | forward => simp only [Move.eval,step_double]; exact ⟨trivial,ha⟩
  | odd =>
    have hca : c*a%3=0 := by rw [Nat.mul_mod,ha,Nat.mul_zero]
    simp [Move.eval,show 2*(c*a)%6≠4 by omega,show 2*a%6≠4 by omega]

private theorem ray_word {d a : Nat} (w : LocalWord d) (ha : a%3=0) (c : Nat) :
    w.run (2^d*(c*a)) = c*w.run (2^d*a) ∧ w.run (2^d*a)%3=0 := by
  induction w generalizing c with
  | nil => simp [LocalWord.run,ha]
  | @add d w p ih =>
    have h := ray_move p (ih 1).2 c
    have h₁ := (ih (2*c)).1
    rw [Nat.mul_assoc 2 c] at h₁
    rw [Nat.pow_succ, Nat.mul_assoc,Nat.mul_assoc (2^d) 2 a,LocalWord.run,
      LocalWord.run,h₁,(ih 2).1,Nat.mul_assoc 2 c]
    exact h

/-- All positive multiples of the root have the same ball type when
the root contains enough factors of two and a factor of three. -/
theorem dyadic_same_ball {a c : Nat} (ha : a%3=0) (hp : 0<a) (hc : 0<c) (r : Nat) :
    SameBall r (2^(2*r+2)*a) (2^(2*r+2)*(c*a)) := by
  apply Matching.balls _ (Nat.mul_pos (Nat.two_pow_pos _) hp)
  constructor
  · rintro _ _ ⟨w,rfl,rfl⟩
    rw [(ray_word w ha c).1]
    exact ⟨Nat.mul_pos hc,fun h => Nat.pos_of_mul_pos_left h⟩
  · rintro _ _ _ _ ⟨w,rfl,rfl⟩ ⟨v,rfl,rfl⟩
    rw [(ray_word w ha c).1,(ray_word v ha c).1]
    exact ⟨congrArg (c*·),Nat.eq_of_mul_eq_mul_left hc⟩

/-- A uniform separation radius for labels of at most k bits must
grow at least linearly in k. The examples already occur on one ray. -/
theorem ball_lower_bound (r : Nat) :
    ∃ x y, 0<x ∧ x<y ∧ y<2^(2*r+5) ∧ Linked x y ∧ SameBall r x y := by
  let d := 2*r+2
  have hp : 0<2^d := Nat.two_pow_pos _
  refine ⟨2^d*3,2^d*(2*3),by omega,by omega,?_,?_,
    dyadic_same_ball (by decide) (by decide) (by decide) r⟩
  · rw [show 2*r+5=d+3 by unfold d; omega,Nat.pow_add 2 d 3]
    exact Nat.mul_lt_mul_of_pos_left (by decide : 2*3 < 2^3) hp
  · rw [Nat.mul_left_comm]
    exact linked_double (by omega)

end Collatz
