import Collatz.SymTall
import Collatz.SymSlide
import Collatz.YStage

/-!
# Translated descent using the symmetric quotient
-/

namespace Collatz.Barrier.Strong.Sym

open Finset Function
open scoped Classical

theorem hold : (1235/1000000:ℝ) ≤ (9989556/10000000:ℝ)^6408 := by
  have h : (9275244/10000000:ℝ) ≤ (9989556/10000000:ℝ)^72 := by norm_num
  rw [show (6408:ℕ) = 72*89 by decide, pow_mul]
  exact (by norm_num : (1235/1000000:ℝ) ≤ (9275244/10000000:ℝ)^89).trans
    (pow_le_pow_left₀ (by norm_num) h _)

theorem separate {k m G : ℕ} (hm : 1000 ≤ m) (hk : 6400*m ≤ k)
    (hg : G ≤ 27*m) : Y.Slide k m G := by
  intro j U s hj hu hu' h₀ h₁ ht hs
  exact full_slide s hm hj (by omega : 1274160*m + 200*(11*m/5+G) ≤ 200*k)
    hu hu' h₀ h₁ ht hs

theorem priced : Y.PricedRate 6400 27 (964898/1000000) :=
  Y.uniform_of_slide (R := 9648979/10000000) (by norm_num) (by norm_num) (by norm_num)
    hold (by norm_num) (by norm_num) (by norm_num) (by linarith only [Trit.z_le])
    (by norm_num) (by norm_num) separate

theorem uniform : UniformRate := priced

end Collatz.Barrier.Strong.Sym
