import Collatz.WeightedStep

/-!
# Iteration at increasing binary scales

In 24 moves, the exponent of the prefix length can grow by a factor
of four. The last move lands directly in the initial window selected
for the next batch. Every inequality uses the same denominator 2^M.
-/
namespace Collatz

theorem AtScale.partialBatch {S P E : Nat → Prop} (hc : CopiedColor S P E)
    {M b Y N D : Nat} (hy : AtScale (Fault P E) M b 40 Y)
    (hb : 128≤b) (hm : ceilingAt b≤M) (hn : 0<N)
    (hs : ∀ x, 0<x → CountBound (Changes S) x D (2^(x*x))) (i : Nat) (hi : i≤23) :
    ∃ X, AtScale (Fault P E) M b (40+5*i) X ∧
      LossStep P N (2^M) (i*(moveFactor D*scaleCost E M b)) Y X := by
  induction i with
  | zero => exact ⟨Y,hy,by simp [LossStep]⟩
  | succ i ih =>
    obtain ⟨Z,hz,he⟩ := ih (by omega)
    obtain ⟨z,hw⟩ := choose_scale (Fault P E) M hb (by omega : 40≤40+5*(i+1)) (by omega)
    have hl := hw.low
    have hu := hw.high
    rw [show 40+5*(i+1)=40+5*i+5 by omega,Nat.add_mul] at hl hu
    obtain ⟨X,h₁,h₂,h₃⟩ := hz.move hc (z := z) (N := N) hb (by omega) (by omega)
      hm hn hs (by rw [Nat.add_mul];omega) (by rw [Nat.add_mul];omega)
    refine ⟨X,⟨z,hw,h₁,h₂⟩,?_⟩
    rw [Nat.succ_mul i]
    exact he.trans h₃ hz.pos

theorem AtScale.batch {S P E : Nat → Prop} (hc : CopiedColor S P E)
    {M b Y N D : Nat} (hy : AtScale (Fault P E) M b 40 Y)
    (hb : 128≤b) (hm : ceilingAt b≤M) (hn : 0<N)
    (hs : ∀ x, 0<x → CountBound (Changes S) x D (2^(x*x))) :
    ∃ X, AtScale (Fault P E) M (b+1) 40 X ∧
      LossStep P N (2^M) (24*moveFactor D*scaleCost E M b) Y X := by
  obtain ⟨Z,hz,he⟩ := hy.partialBatch hc hb hm hn hs 23 (by decide)
  obtain ⟨z,hw⟩ := choose_scale (Fault P E) M (b := b+1) (by omega)
    (Nat.le_refl 40) (by decide)
  have hl := hw.low
  have hu := hw.high
  rw [Nat.pow_succ',Nat.mul_mul_mul_comm 2] at hl hu
  obtain ⟨X,h₁,h₂,h₃⟩ := hz.move hc (z := z) (N := N) hb (by omega) (by omega)
    hm hn hs (by omega) (by omega)
  refine ⟨X,⟨z,hw,h₁,h₂⟩,?_⟩
  rw [Nat.mul_assoc 24,show (24:Nat)=23+1 by decide,Nat.succ_mul 23]
  exact he.trans h₃ hz.pos

theorem AtScale.iterate {S P E : Nat → Prop} (hc : CopiedColor S P E)
    {M b N D : Nat} (hN : AtScale (Fault P E) M b 40 N)
    (hb : 128≤b) (hs : ∀ x, 0<x → CountBound (Changes S) x D (2^(x*x)))
    (d : Nat) (hm : ceilingAt (b+d)≤M) :
    ∃ X, AtScale (Fault P E) M (b+d) 40 X ∧
      2^M*loss P N X ≤ (24*moveFactor D*windowSum (scaleCost E M) b d)*N*X := by
  induction d with
  | zero => exact ⟨N,hN,by simp [loss_self,windowSum]⟩
  | succ d ih =>
    have hl := Nat.le_trans (ceiling_mono (by omega : b+d≤b+(d+1))) hm
    obtain ⟨Y,hy,hy'⟩ := ih hl
    obtain ⟨X,hx,hx'⟩ := hy.batch hc (by omega) hl hN.pos hs
    refine ⟨X,hx,?_⟩
    rw [windowSum,Nat.mul_add (24*moveFactor D)]
    apply Nat.le_of_mul_le_mul_right _ hy.pos
    unfold LossStep at hx'
    rw [Nat.mul_assoc (2^M)]
    apply Nat.le_trans hx'
    rw [Nat.add_mul,Nat.add_mul,Nat.add_mul]
    apply Nat.add_le_add_right
    rw [← Nat.mul_assoc,Nat.mul_right_comm _ X Y]
    exact Nat.mul_le_mul_right _ hy'

end Collatz
