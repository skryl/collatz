import Collatz.GapScore
import Collatz.Magnitude

/-!
# Integer weights for the offset estimate

Clear the denominators of (19/20)^k up to height H. The correction
24320 (k+40) (19/20)^k has second difference 64 (k+1) (19/20)^k.
This compensates for the additive terms at each change of gap.
-/
namespace Collatz

def weight (H k : Nat) : Nat := 19^k * 20^(H-k)

theorem weight_zero (H : Nat) : weight H 0 = 20^H := by simp [weight]

theorem weight_step {H k : Nat} (h : k<H) : 20*weight H (k+1) = 19*weight H k := by
  unfold weight
  rw [Nat.pow_succ,show H-k=H-(k+1)+1 by omega,Nat.pow_succ 20]
  ac_rfl

theorem weight_le {H k : Nat} (h : k≤H) : weight H k ≤ 20^H := by
  induction k with
  | zero => exact Nat.le_of_eq (weight_zero _)
  | succ k ih =>
    have := ih (by omega)
    have := weight_step (H := H) (k := k) (by omega)
    omega

def rebate (H k : Nat) : Nat := 24320 * (k+40) * weight H k

private theorem rebate_step {H k : Nat} (h : k<H) : rebate H (k+1) ≤ rebate H k := by
  unfold rebate
  have he := weight_step h
  have hg := congrArg (fun x => k*x) he
  grind

theorem rebate_le {H k : Nat} (h : k≤H) : rebate H k ≤ 972800*20^H := by
  induction k with
  | zero => rw [rebate,weight_zero]; exact Nat.le_refl _
  | succ k ih => exact Nat.le_trans (rebate_step (by omega)) (ih (by omega))

theorem rebate_curve {H k : Nat} (h : k+1<H) :
    rebate H (k+2) + rebate H k =
    2*rebate H (k+1) + 64*(k+2)*weight H (k+1) := by
  have hl := weight_step h
  have hr := weight_step (H := H) (k := k) (by omega)
  have el := congrArg (fun x => k*x) hl
  have er := congrArg (fun x => k*x) hr
  unfold rebate
  grind

/-- At positive gap and an odd offset the next gap is one higher
or one lower. Both the wait and the rounding errors fit under the
curvature of the correction. -/
private theorem weighted_move {l r w a b c x y k : Nat} (hl : 20*l=19*w)
    (hr : 19*r=20*w) (ha : 100*a ≤ 71*c+300) (hb : 100*b ≤ 123*c+300)
    (hx : x ≤ 4*(k+2)) (hy : y ≤ 4*k) :
    l*(a+4*x)+r*(b+4*y) ≤ 2*(w*c)+64*(k+2)*w := by
  have h₁ := Nat.mul_le_mul_left w ha
  have h₂ := Nat.mul_le_mul_left w hb
  have h₃ := Nat.mul_le_mul_left w hx
  have h₄ := Nat.mul_le_mul_left w hy
  have g₁ := congrArg (fun z => z*(a+4*x)) hl
  have g₂ := congrArg (fun z => z*(b+4*y)) hr
  grind

noncomputable def Offset.mass (H : Nat) (s : Offset) : Nat :=
  weight H s.gap * (s.size + 4*s.delay)

noncomputable def Offset.adjusted (H : Nat) (s : Offset) : Nat :=
  (972800*20^H - rebate H s.gap) + s.mass H

theorem Offset.adjusted_le (s : Offset) {H : Nat} (hb : s.gap≤H) :
    s.adjusted H ≤ 20^H*(972800+s.size+16*s.gap) := by
  have h := Nat.mul_le_mul (weight_le hb)
    (show s.size+4*s.delay ≤ s.size+16*s.gap by have := s.delay_bound; omega)
  rw [adjusted,mass,Nat.add_assoc,Nat.mul_add (20^H),Nat.mul_comm _ 972800]
  omega

theorem Offset.adjusted_drop (s : Offset) {H : Nat} (hk : 0<s.gap) (hb : s.gap<H) :
    s.left.adjusted H + s.right.adjusted H ≤ 2*s.adjusted H := by
  by_cases he : s.delta%2=0
  · have hl : s.left.gap=s.gap := by simp [left,he]
    have hr : s.right.gap=s.gap := by simp [right,he]
    have h : (s.left.size+4*s.left.delay) + (s.right.size+4*s.right.delay) ≤
        2*(s.size+4*s.delay) := by
      have := s.holding hk he
      have := s.size_left
      have := s.size_right
      omega
    have g := Nat.mul_le_mul_left (weight H s.gap) h
    rw [Nat.mul_add,Nat.mul_left_comm _ 2] at g
    unfold adjusted mass
    rw [hl,hr]
    omega
  · obtain ⟨k,hk'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    rw [← Nat.add_one] at hk'
    have hl : s.left.gap=k+2 := by simp [left,he,hk']
    have hr : s.right.gap=k := by simp [right,he,hk']
    have hm := weighted_move (weight_step (H := H) (k := k+1) (by omega))
      (weight_step (H := H) (k := k) (by omega)).symm s.size_left s.size_right
      (show s.left.delay ≤ 4*(k+2) by rw [← hl]; exact s.left.delay_bound)
      (show s.right.delay ≤ 4*k by rw [← hr]; exact s.right.delay_bound)
    have h₀ := rebate_le (H := H) (k := k+1) (by omega)
    have h₁ := rebate_le (H := H) (k := k+2) (by omega)
    have h₂ := rebate_le (H := H) (k := k) (by omega)
    have hc := rebate_curve (H := H) (k := k) (by omega)
    rw [show k+1+1=k+2 by rfl] at hm
    unfold adjusted mass
    rw [hl,hr,hk',s.delay_odd he,Nat.mul_zero,Nat.add_zero s.size]
    omega

end Collatz
