import Collatz.ChargeGrid

/-!
# Landing at a prescribed binary scale

Allow t=2m shortcut digits with 8K≤m≤16K. The target grid has
size floor(Y 4^m / 3^(m+J)) with 4J≤K. Consecutive ratios differ
by just 4/3, so no binary scale in the required range is skipped.
-/
namespace Collatz

theorem small_ratio {K J : Nat} (hk : 0<K) :
    2^(2*(8*K)) < 2^(4*K)*3^(8*K+J) := by
  have h : 2^(12*K)<3^(8*K) := by
    rw [Nat.pow_mul,Nat.pow_mul]
    exact Nat.pow_lt_pow_left (by decide) (by omega)
  calc
    _ = 2^(4*K)*2^(12*K) := by rw [← Nat.pow_add]; congr 1;omega
    _ < 2^(4*K)*3^(8*K) := Nat.mul_lt_mul_of_pos_left h (Nat.two_pow_pos _)
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))

theorem large_ratio {K J : Nat} (hj : 4*J≤K) :
    3^(16*K+J) ≤ 2^(26*K) := by
  have he : 3^((16*K+J)*4)≤2^((26*K)*4) := by
    apply Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<3)
      (by omega : (16*K+J)*4≤65*K))
    rw [show 26*K*4=104*K by omega,Nat.pow_mul,Nat.pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  rw [Nat.pow_mul,Nat.pow_mul] at he
  exact Nat.le_of_not_gt fun e => Nat.not_lt_of_ge he (Nat.pow_lt_pow_left e (by decide))

theorem grid_ratio {m K J : Nat} (hl : 8*K≤m) (hj : 4*J≤K) :
    3^(m+J)≤2^(2*m) := by
  have hh : 3^((m+J)*8)≤2^((2*m)*8) := by
    apply Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<3)
      (by omega : (m+J)*8 ≤ 9*m))
    rw [show 2*m*8=16*m by omega,Nat.pow_mul,Nat.pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  rw [Nat.pow_mul,Nat.pow_mul] at hh
  exact Nat.le_of_not_gt fun e => Nat.not_lt_of_ge hh (Nat.pow_lt_pow_left e (by decide))

theorem grid_landing {h z Y K J : Nat} (hk : 0<K) (hj : 4*J≤K)
    (hl : 2^h≤Y) (hu : Y≤2^(h+1)) (hz : h+1+4*K≤z) (hz' : z≤h+6*K) :
    ∃ m X, 8*K≤m ∧ m≤16*K ∧ GridSize (2*m) (m+J) X Y h ∧ 2^z≤X ∧ X≤2^(z+1) := by
  let P := fun i => 2^z*3^(8*K+i+J)≤Y*2^(2*(8*K+i))
  have p₀ : ¬ P 0 := by
    simp only [P,Nat.add_zero,Nat.not_le]
    calc
      _ ≤ 2^(h+1)*2^(2*(8*K)) := Nat.mul_le_mul_right _ hu
      _ < 2^(h+1)*(2^(4*K)*3^(8*K+J)) :=
        Nat.mul_lt_mul_of_pos_left (small_ratio hk) (Nat.two_pow_pos _)
      _ ≤ _ := by
        rw [← Nat.mul_assoc,← Nat.pow_add]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hz)
  have p₁ : P (8*K) := by
    unfold P
    rw [show 8*K+8*K=16*K by omega]
    calc
      _ ≤ 2^(h+6*K)*2^(26*K) :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hz') (large_ratio hj)
      _ = 2^h * 2^(2*(16*K)) := by rw [← Nat.pow_add,← Nat.pow_add];congr 1;omega
      _ ≤ _ := Nat.mul_le_mul_right _ hl
  obtain ⟨i,hi,h₁,h₂⟩ := crossing p₀ p₁
  let m := 8*K+i+1
  let X := Y*2^(2*m)/3^(m+J)
  have hm : 8*K≤m ∧ m≤16*K := by unfold m;omega
  have hp : 0<3^(m+J) := Nat.pow_pos (by decide)
  refine ⟨m,X,hm.1,hm.2,⟨hl,hu,grid_ratio hm.1 hj,rfl⟩,
    (Nat.le_div_iff_mul_le hp).mpr h₂,?_⟩
  have hb : Y*2^(2*m) ≤ 2^(z+1)*3^(m+J) := by
    unfold P at h₁
    rw [show 2*m=2*(8*K+i)+2 by unfold m;omega,
      show m+J=8*K+i+J+1 by unfold m;omega,
      Nat.pow_add 2 _ 2,← Nat.mul_assoc,Nat.pow_succ 2 z,Nat.pow_succ 3 (8*K+i+J)]
    have hg := Nat.le_of_lt (Nat.lt_of_not_ge h₁)
    apply Nat.le_trans (Nat.mul_le_mul_right _ hg)
    rw [Nat.mul_mul_mul_comm (2^z) 2]
    omega
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans (Nat.div_mul_le_self _ _) hb) hp

end Collatz
