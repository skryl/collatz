import Collatz.FactorTall
import Collatz.FactorSlide
import Collatz.YStage

/-!
# Translated descent using the factorial quotient
-/

namespace Collatz.Barrier.Strong.Factor

open Finset Function
open scoped Classical

theorem hold : (1035/1000000:ℝ) ≤ (99863501/100000000:ℝ)^5032 := by
  have h : (911300365/1000000000:ℝ) ≤ (99863501/100000000:ℝ)^68 := by norm_num
  rw [show (5032:ℕ) = 68*74 by decide, pow_mul]
  exact (by norm_num : (1035/1000000:ℝ) ≤ (911300365/1000000000:ℝ)^74).trans
    (pow_le_pow_left₀ (by norm_num) h _)

theorem separate {k m G : ℕ} (hm : 10000000 ≤ m) (hk : 5030*m ≤ k)
    (hg : G ≤ 27*m) : Y.Slide k m G := by
  intro j U s hj hu hu' h₀ h₁ ht hs
  exact full_slide s hm hj (by omega : 1000000*m + 200*(11*m/5+G) ≤ 200*k)
    hu hu' h₀ h₁ ht hs

private theorem affordable (m : ℕ) : Trit.Affordable (19*m/10) m 49 := by
  unfold Trit.Affordable
  apply le_of_pow_le_pow_left₀ (by decide : 10 ≠ (0:ℕ)) (by positivity)
  rw [← pow_mul, pow_right_comm (49:ℝ)]
  calc
    _ ≤ ((1403/1000:ℝ)^4*2)^(19*m) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    _ ≤ _ := by rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

theorem priced : Y.PricedAt (fun m => 19*m/10) 5030 27 (964589/1000000) :=
  Y.uniform_at (W := fun m => 19*m/10) (R := 9645888/10000000) (M := 10000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro m; omega) affordable (by norm_num) (by norm_num) (by norm_num)
    hold (by norm_num) (by norm_num) (by norm_num) (by linarith only [Trit.z_le])
    (by norm_num) (by norm_num) separate

theorem uniform : UniformRate := priced

end Collatz.Barrier.Strong.Factor
