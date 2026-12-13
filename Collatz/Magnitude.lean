import Collatz.BinaryPair

/-!
# An integer square-root estimate for the normalized offset

Take the floor of √(|c|/3^k). The rational bounds 71/100 and
123/100 allow a small exponential weight on the gap. The additive
constants cover both the rounding and the translation in each map.
-/
namespace Collatz

def Offset.size (s : Offset) : Nat := Nat.sqrt (s.delta.natAbs / 3^s.gap)

theorem Offset.size_lower (s : Offset) :
    s.size * s.size * 3^s.gap ≤ s.delta.natAbs :=
  (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mp (Nat.sqrt_le _)

theorem Offset.size_upper (s : Offset) :
    s.delta.natAbs < (s.size+1)*(s.size+1)*3^s.gap :=
  (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mp (Nat.lt_succ_sqrt _)

private theorem small_root {x y : Nat} (h : 2*(y*y) ≤ (x+1)*(x+1)+2) :
    100*y ≤ 71*x+300 := by
  apply Nat.le_of_not_gt
  intro hn
  have he := Nat.mul_le_mul (Nat.le_of_lt hn) (Nat.le_of_lt hn)
  grind

private theorem large_root {x y : Nat} (h : 2*(y*y) ≤ 3*((x+1)*(x+1))+2) :
    100*y ≤ 123*x+300 := by
  apply Nat.le_of_not_gt
  intro hn
  have he := Nat.mul_le_mul (Nat.le_of_lt hn) (Nat.le_of_lt hn)
  grind

theorem Offset.size_left (s : Offset) : 100*s.left.size ≤ 71*s.size+300 := by
  apply small_root
  have hl := s.left.size_lower
  have hu := s.size_upper
  have hp : 0 < 3^s.gap := Nat.pow_pos (by decide)
  by_cases h : s.delta%2=0
  · apply Nat.le_of_mul_le_mul_right _ hp
    rw [Nat.add_mul,Nat.mul_assoc 2 (s.left.size*s.left.size)]
    rw [show s.left.gap=s.gap by simp [left,h],
      show s.left.delta=s.delta/2 by simp [left,h]] at hl
    omega
  · have he : 2*s.left.delta.natAbs ≤ 3*s.delta.natAbs+2 := by
      rw [show s.left.delta=(3*s.delta+1)/2 by simp [left,h]]
      omega
    have hq : 3^(s.gap+1)=3^s.gap*3 := Nat.pow_succ _ _
    apply Nat.le_of_mul_le_mul_right _ (show 0<3^(s.gap+1) from Nat.pow_pos (by decide))
    rw [Nat.add_mul,Nat.mul_assoc 2 (s.left.size*s.left.size),hq,
      ← Nat.mul_assoc ((s.size+1)*(s.size+1))]
    rw [show s.left.gap=s.gap+1 by simp [left,h],hq] at hl
    omega

theorem Offset.size_right (s : Offset) : 100*s.right.size ≤ 123*s.size+300 := by
  apply large_root
  have hl := s.right.size_lower
  have hu := s.size_upper
  by_cases h : s.delta%2=0
  · have hp : 0 < 3^s.gap := Nat.pow_pos (by decide)
    have he : 2*s.right.delta.natAbs ≤ 3*s.delta.natAbs+2*3^s.gap := by
      rw [show s.right.delta=(3*s.delta+1-3^s.gap)/2 by simp [right,h],
        show (3:Int)^s.gap=((3^s.gap : Nat):Int) by simp]
      omega
    apply Nat.le_of_mul_le_mul_right _ hp
    rw [Nat.add_mul,Nat.mul_assoc 2 (s.right.size*s.right.size),Nat.mul_assoc 3]
    rw [show s.right.gap=s.gap by simp [right,h]] at hl
    omega
  by_cases hk : s.gap=0
  · have he : 2*s.right.delta.natAbs ≤ 3*s.delta.natAbs+2 := by
      rw [show s.right.delta=(1-3*s.delta)/2 by simp [right,h,hk]]
      omega
    rw [show s.right.gap=1 by simp [right,h,hk],Nat.pow_one] at hl
    rw [hk,Nat.pow_zero,Nat.mul_one] at hu
    omega
  · obtain ⟨k,hk'⟩ := Nat.exists_eq_succ_of_ne_zero hk
    have hp : 0<3^k := Nat.pow_pos (by decide)
    have he : 2*s.right.delta.natAbs ≤ s.delta.natAbs+2*3^k := by
      rw [show s.right.delta=(s.delta-3^k)/2 by simp [right,h,hk'],
        show (3:Int)^k=((3^k : Nat):Int) by simp]
      omega
    apply Nat.le_of_mul_le_mul_right _ hp
    rw [Nat.add_mul,Nat.mul_assoc 2 (s.right.size*s.right.size),Nat.mul_assoc 3]
    rw [show s.right.gap=k by simp [right,h,hk']] at hl
    rw [hk',Nat.pow_succ,← Nat.mul_assoc] at hu
    omega

end Collatz
