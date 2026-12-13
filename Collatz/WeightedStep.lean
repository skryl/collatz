import Collatz.WeightScale

/-!
# One move between inexpensive binary scales

The same bound holds for any of the 24 moves, independent of the
location chosen for the next step. Multiply the normalized cost by
a fixed constant that depends only on the uniform pair estimate.
-/
namespace Collatz

def moveFactor (D : Nat) := D+100000000000000

def AtScale (F : Nat → Prop) (M b r Y : Nat) : Prop :=
  ∃ h, LightWindow F M (tilt b) (2^b) r h ∧ 2^h≤Y ∧ Y≤2^(h+1)

theorem AtScale.pos {F : Nat → Prop} {M b r Y : Nat} (h : AtScale F M b r Y) : 0<Y := by
  obtain ⟨_,_,hl,_⟩ := h
  exact Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hl

theorem choose_scale (F : Nat → Prop) (M : Nat) {b r : Nat} (hb : 128≤b)
    (hr : 40≤r) (hr' : r≤160) : ∃ h, LightWindow F M (tilt b) (2^b) r h :=
  light_choice _ _ (tilt_pos _) (tilt_room hb).1 hr hr'

theorem LossStep.relax {P : Nat → Prop} {N W A B Y X : Nat}
    (h : LossStep P N W A Y X) (he : A≤B) : LossStep P N W B Y X :=
  Nat.le_trans h (Nat.add_le_add_left (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ he))) _)

theorem light_cost {P E : Nat → Prop} (hc : CopiesExcept P E)
    {A b M : Nat} (hm : ceilingAt b≤M)
    (ha : 2^b*A ≤ 32768*tilt b*chargeOn (Fault P E) M 0 (162*(2^b*2^b))) (D : Nat) :
    2^(M-tilt b*tilt b)*(D+6)+64000256*A ≤ moveFactor D*scaleCost E M b := by
  let w := 162*(2^b*2^b)
  have hw : w+1≤M-b := (ceiling_bounds hm).2
  have h : A ≤ 32768*tilt b*(4*2^(M-b)+14*chargeOn E (M-b) 0 (w+1)) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos b)
    apply Nat.le_trans ha
    rw [chargeOn_scale (b := b) _ (by omega : b+(0+162*(2^b*2^b))≤M),
      Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hc.total hw))
  apply Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 64000256 h) _)
  let L := 2^(M-tilt b*tilt b)
  let U := tilt b*2^(M-b)
  let V := tilt b*chargeOn E (M-b) 0 (w+1)
  change L*(D+6)+_ ≤ (D+100000000000000)*(L+U+V)
  rw [Nat.mul_assoc 32768,Nat.mul_add (tilt b),
    Nat.mul_left_comm (tilt b) 4,Nat.mul_left_comm (tilt b) 14]
  change L*(D+6)+64000256*(32768*(4*U+14*V)) ≤ _
  rw [Nat.add_mul,Nat.mul_add L]
  have := Nat.mul_le_mul_left D (show L≤L+U+V by omega)
  rw [Nat.mul_comm L D]
  omega

theorem AtScale.move {S P E : Nat → Prop} (hc : CopiedColor S P E)
    {M b r Y N D z : Nat} (hy : AtScale (Fault P E) M b r Y)
    (hb : 128≤b) (hr : 40≤r) (hr' : r≤155)
    (hm : ceilingAt b≤M) (hn : 0<N)
    (hs : ∀ x, 0<x → CountBound (Changes S) x D (2^(x*x)))
    (hz : (r+5)*(2^b*2^b)≤z) (hz' : z≤(r+6)*(2^b*2^b)) :
    ∃ X, 2^z≤X ∧ X≤2^(z+1) ∧
      LossStep P N (2^M) (moveFactor D*scaleCost E M b) Y X := by
  obtain ⟨h,hw,hl,hu⟩ := hy
  have hv := (tilt_room hb).1
  have he := (ceiling_bounds hm).2
  obtain ⟨m,X,s,h₁,h₂,h₃,c,h₄⟩ := hw.grid (tilt_pos b) hv hr' (by omega) hl hu hz hz'
  have hq := Nat.le_trans (Nat.mul_le_mul_right _ hr) hw.low
  have ht := adaptive_step hc c hn (tilt_pos b) (by have := tilt_pos b;omega)
    (Nat.pow_le_pow_right (by decide) (tilt_limit hb)) h₁ hq hs
  exact ⟨X,h₂,h₃,ht.relax (light_cost hc.copies hm h₄ D)⟩

end Collatz
