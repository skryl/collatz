import Collatz.CarryWindow

/-! # Two independent conditional draws and their collision score -/

namespace Collatz.Carry
open Finset
noncomputable section

namespace Law
variable {G A B X Y : Type*} [Fintype G] [Fintype A] [Fintype B] [Fintype X] [Fintype Y]

section
variable [AddCommGroup G]

def mix (μ ν : Law G) : Law G where
  p := conv μ.p ν.p
  nonneg z := sum_nonneg fun x _ => mul_nonneg (ν.nonneg _) (μ.nonneg _)
  total := by
    unfold conv
    rw [sum_comm]
    simp only [← mul_sum, show ∀ x, ∑ z, μ.p (z-x) = 1 from fun x =>
      ((Equiv.subRight x).sum_comp μ.p).trans μ.total, mul_one, ν.total]

theorem mix_expct (μ ν : Law G) (f : G → ℝ) :
    (μ.mix ν).expct f = μ.expct (fun x => ν.expct fun y => f (x+y)) := by
  rw [μ.expct_comm ν (fun x y => f (x+y))]
  simp only [expct, mix, conv, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [← (Equiv.addRight y).sum_comp]
  simp only [Equiv.coe_addRight, add_sub_cancel_right, mul_assoc]
  simp

theorem mix_push [DecidableEq G] (μ : Law A) (ν : Law B) (p : A → G) (s : B → G)
    (f : G → ℝ) :
    ((μ.push p).mix (ν.push s)).expct f =
      μ.expct fun x => ν.expct fun y => f (p x+s y) := by
  simp only [mix_expct, expct_push]

end

variable [DecidableEq X] [DecidableEq Y]

theorem double_tower (μ : Law A) (ν : Law B) (p : A → X) (s : B → Y)
    (f : A → B → ℝ) :
    μ.expct (fun x => ν.expct (f x)) =
      (μ.push p).expct fun u => (ν.push s).expct fun v =>
        (μ.post p u).expct fun x => (ν.post s v).expct (f x) := by
  rw [← μ.tower p (fun _ x => ν.expct (f x))]
  apply (μ.push p).eq_pos
  intro u _
  rw [Law.expct_comm (ν.push s)]
  simp_rw [ν.tower s (fun _ => f _)]

theorem mix_affine_le {q L k : ℕ} [NeZero q] (hq : q = 3^L)
    (μ : Law A) (ν : Law B) (p : A → ZMod (q^k)) (s : B → ZMod (q^k))
    (f : A → B → ℝ) (g : ZMod (q^k) → ℝ)
    (hg : ∀ π : Law (ZMod (q^k)), π.expct g ≤ sqMass π.p) (a : ℕ) (b : ZMod (q^k))
    (he : ∀ x y, 0 < μ.p x → 0 < ν.p y →
       f x y = g ((↑(2^a:ℕ) : ZMod (q^k))*(p x+s y)+b)) :
    μ.expct (fun x => ν.expct (f x)) ≤ sqMass (conv (μ.push p).p (ν.push s).p) := by
  let π := (μ.push p).mix (ν.push s)
  let φ (z : ZMod (q^k)) := (↑(2^a:ℕ) : ZMod (q^k))*z+b
  have h := (hg (π.push φ)).trans_eq (square_affine_score hq k a b π)
  unfold π at h
  rw [expct_push, mix_push] at h
  exact le_trans (μ.eq_pos (fun x hx => ν.eq_pos (fun y hy => he x y hx hy))).le h

end Law
end
end Collatz.Carry
