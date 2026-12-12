import Collatz.PacedY
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Trading a small amount of exponent for an earlier deadline

For each calibrated schedule with extra rank allowance `R / w`,
the power of the target drops by at most `1 / w`. The original
clock corresponds to `w = 0` using division by zero in Lean.
-/

namespace Collatz.Barrier.Strong.Y

open Finset Plan.Paced
open scoped Classical

private theorem upper_price (c : Budget) (hw : 1700 ≤ c.w) :
    c.price (965374/1000000) ≤ 9659067/10000000 := by
  have hp : (0:ℝ) < c.w := by exact_mod_cast (show 0 < c.w by omega)
  have hl : (1700:ℝ) ≤ c.w := by exact_mod_cast hw
  have h : (2:ℝ)^(1/(c.w:ℝ)) ≤ 100041/100000 := by
    apply (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (show 1/(c.w:ℝ) ≤ 1/1700 by gcongr)).trans
    apply le_of_pow_le_pow_left₀ (by decide : 1700 ≠ 0) (by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show (1/1700:ℝ) * (1700:ℕ) = 1 by norm_num, Real.rpow_one]
    have h₁ : (10417/10000:ℝ) ≤ (100041/100000:ℝ)^100 := by norm_num
    apply le_trans (b := (10417/10000:ℝ)^17) (by norm_num)
    rw [show 1700 = 100*17 by decide, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) h₁ _
  unfold Budget.price
  linarith only [h]

private theorem lower_price (c : Budget) (hw : 1700 ≤ c.w) :
    965374/1000000 * (1 + 693/1000/c.w) ≤ c.price (965374/1000000) := by
  unfold Budget.price
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Real.rpow_def_of_pos (by norm_num)]
  have hp : (0:ℝ) < c.w := by exact_mod_cast (show 0 < c.w by omega)
  have he := Real.add_one_le_exp (Real.log 2 * (1/(c.w:ℝ)))
  have hl : 693/1000 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  rw [mul_one_div] at he ⊢
  apply le_trans _ he
  rw [add_comm]
  exact add_le_add_left (div_le_div_of_nonneg_right hl hp.le) _

private noncomputable def certify (c : Budget) (V C j : ℕ) (hw : 1700 ≤ c.w)
    (h₁ : 33 ≤ C) (h₂ : C ≤ 128) (h₃ : c.B+9 ≤ C) (h₄ : c.N ≤ 2*V)
    (hl : (9659067/10000000:ℝ)^(V+1) ≤ (965374/1000000 * (1+693/1000/(c.w:ℝ)))^V)
    (ht : let A := (V+1)*c.N
          let E := 2*V-c.N
          (C-10)*E*10^j ≤ 10*A*9^j ∧
          9*A*9^j ≤ (C-10)*E*10^j ∧
          ((j+1)*A+c.B*(V*c.N))*9^j ≤ C*A*9^j + (C-10)*E*10^j) :
    Cadence (965374/1000000) where
  c := c
  V := V
  C := C
  lo := h₁
  hi := h₂
  room := h₃
  nesting := h₄
  initial := by norm_num
  upper := upper_price c hw
  lower := hl.trans (pow_le_pow_left₀ (by positivity) (lower_price c hw) _)
  tangent := ⟨j,ht⟩


private def budget60 : Budget where
  mode := .short
  w := 20000
  N := 61
  b := 41
  B := 46
  width := Or.inl (by decide)
  lift := by decide
  room := by decide
  starts := by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega
  time := by intro R hR Q hQ; norm_num [Plan.Paced.Mode.extra]; omega

noncomputable def cadence60 : Cadence (965374/1000000) :=
  certify budget60 67 60 23 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by norm_num [budget60]) (by decide)

private def budget56 : Budget where
  mode := .short
  w := 10000
  N := 72
  b := 35
  B := 39
  width := Or.inl (by decide)
  lift := by decide
  room := by decide
  starts := by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega
  time := by intro R hR Q hQ; norm_num [Plan.Paced.Mode.extra]; omega

noncomputable def cadence56 : Cadence (965374/1000000) :=
  certify budget56 71 56 26 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by norm_num [budget56]) (by decide)

private def budget52 : Budget where
  mode := .short
  w := 5300
  N := 91
  b := 27
  B := 30
  width := Or.inl (by decide)
  lift := by decide
  room := by decide
  starts := by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega
  time := by intro R hR Q hQ; norm_num [Plan.Paced.Mode.extra]; omega

noncomputable def cadence52 : Cadence (965374/1000000) :=
  certify budget52 82 52 30 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by norm_num [budget52]) (by decide)

private def budget49 : Budget where
  mode := .short
  w := 4200
  N := 80
  b := 27
  B := 30
  width := Or.inl (by decide)
  lift := by decide
  room := by decide
  starts := by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega
  time := by intro R hR Q hQ; norm_num [Plan.Paced.Mode.extra]; omega

noncomputable def cadence49 : Cadence (965374/1000000) :=
  certify budget49 89 49 27 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by norm_num [budget49]) (by decide)

private def budget46 : Budget where
  mode := .short
  w := 3000
  N := 75
  b := 25
  B := 28
  width := Or.inl (by decide)
  lift := by decide
  room := by decide
  starts := by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega
  time := by intro R hR Q hQ; norm_num [Plan.Paced.Mode.extra]; omega

noncomputable def cadence46 : Cadence (965374/1000000) :=
  certify budget46 108 46 26 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by norm_num [budget46]) (by decide)

private def budget42 : Budget where
  mode := .short
  w := 2200
  N := 104
  b := 18
  B := 20
  width := Or.inl (by decide)
  lift := by decide
  room := by decide
  starts := by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega
  time := by intro R hR Q hQ; norm_num [Plan.Paced.Mode.extra]; omega

noncomputable def cadence42 : Cadence (965374/1000000) :=
  certify budget42 146 42 30 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by norm_num [budget42]) (by decide)

private def budget40 : Budget where
  mode := .short
  w := 1910
  N := 94
  b := 18
  B := 20
  width := Or.inl (by decide)
  lift := by decide
  room := by decide
  starts := by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega
  time := by intro R hR Q hQ; norm_num [Plan.Paced.Mode.extra]; omega

noncomputable def cadence40 : Cadence (965374/1000000) :=
  certify budget40 183 40 28 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by norm_num [budget40]) (by decide)

private def budget39 : Budget where
  mode := .short
  w := 1700
  N := 86
  b := 18
  B := 20
  width := Or.inl (by decide)
  lift := by decide
  room := by decide
  starts := by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega
  time := by intro R hR Q hQ; norm_num [Plan.Paced.Mode.extra]; omega

noncomputable def cadence39 : Cadence (965374/1000000) :=
  certify budget39 240 39 27 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by norm_num [budget39]) (by decide)

/-- Each pair gives a shortcut coefficient and a power of the target.
The ordinary coefficient is 137/84 times the shortcut coefficient. -/
theorem earlier_clocks (h : UniformRate) (C : ℕ) (a : ℝ)
    (pair : (C,a) ∈ ([(60,5079/100000), (56,5074/100000), (52,1013/20000),
      (49,253/5000), (46,101/2000), (42,5038/100000), (40,100631/2000000),
      (39,201/4000)] : List (ℕ × ℝ))) :
    ∃ K : ℝ, 0 < K ∧ ∀ B > 0, ∀ X : ℕ,
      (stalled C B X).card * (B:ℝ)^a ≤ K * X := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at pair
  rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact paced_power h cadence60 rfl _ (by norm_num)
      (by change _ + 1/((20000:ℕ):ℝ) ≤ _; norm_num)
  · exact paced_power h cadence56 rfl _ (by norm_num)
      (by change _ + 1/((10000:ℕ):ℝ) ≤ _; norm_num)
  · exact paced_power h cadence52 rfl _ (by norm_num)
      (by change _ + 1/((5300:ℕ):ℝ) ≤ _; norm_num)
  · exact paced_power h cadence49 rfl _ (by norm_num)
      (by change _ + 1/((4200:ℕ):ℝ) ≤ _; norm_num)
  · exact paced_power h cadence46 rfl _ (by norm_num)
      (by change _ + 1/((3000:ℕ):ℝ) ≤ _; norm_num)
  · exact paced_power h cadence42 rfl _ (by norm_num)
      (by change _ + 1/((2200:ℕ):ℝ) ≤ _; norm_num)
  · exact paced_power h cadence40 rfl _ (by norm_num)
      (by change _ + 1/((1910:ℕ):ℝ) ≤ _; norm_num)
  · exact paced_power h cadence39 rfl _ (by norm_num)
      (by change _ + 1/((1700:ℕ):ℝ) ≤ _; norm_num)

end Collatz.Barrier.Strong.Y
