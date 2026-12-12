import Collatz.PacedX
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Trading a small amount of exponent for an earlier deadline

For each calibrated schedule with extra rank allowance `R / w`,
the power of the target drops by at most `1 / w`. The original
clock corresponds to `w = 0` using division by zero in Lean.
-/

namespace Collatz.Barrier.Strong.X

open Finset Plan.Paced
open scoped Classical

private theorem upper_price (c : Budget) (hw : 1700 ≤ c.w) :
    c.price (9655/10000) ≤ 9659067/10000000 := by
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
    9655/10000 * (1 + 693/1000/c.w) ≤ c.price (9655/10000) := by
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
    (hl : (9659067/10000000:ℝ)^(V+1) ≤ (9655/10000 * (1+693/1000/(c.w:ℝ)))^V)
    (ht : let A := (V+1)*c.N
          let E := 2*V-c.N
          (C-10)*E*10^j ≤ 10*A*9^j ∧
          9*A*9^j ≤ (C-10)*E*10^j ∧
          ((j+1)*A+c.B*(V*c.N))*9^j ≤ C*A*9^j + (C-10)*E*10^j) :
    Cadence (9655/10000) where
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

private theorem tenth (r : ℝ) (n : ℕ)
    (h : (9659067/10000000:ℝ)^n ≤ (100347/100000)*r^n) :
    (9659067/10000000:ℝ)^(n*10+1) ≤ r^(n*10) := by
  rw [pow_succ', pow_mul, pow_mul]
  apply le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) h 10) (by norm_num))
  rw [mul_pow, ← mul_assoc]
  exact mul_le_of_le_one_left (by positivity) (by norm_num)

private def budget59 : Budget where
  w := 20000
  mode := .full
  N := 76
  b := 39
  B := 43
  width := Or.inl (by decide)
  lift := by decide
  room := by decide
  starts := by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega
  time := by intro R hR Q hQ; norm_num [Plan.Paced.Mode.extra]; omega

noncomputable def cadence59 : Cadence (9655/10000) :=
  certify budget59 88 59 24 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by norm_num [budget59]) (by decide)

private def budget55 : Budget where
  w := 10000
  mode := .full
  N := 96
  b := 32
  B := 35
  width := Or.inl (by decide)
  lift := by decide
  room := by decide
  starts := by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega
  time := by intro R hR Q hQ; norm_num [Plan.Paced.Mode.extra]; omega

noncomputable def cadence55 : Cadence (9655/10000) :=
  certify budget55 97 55 29 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by norm_num [budget55]) (by decide)

private def budget47 : Budget where
  w := 4000
  mode := .full
  N := 118
  b := 22
  B := 24
  width := Or.inl (by decide)
  lift := by decide
  room := by decide
  starts := by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega
  time := by intro R hR Q hQ; norm_num [Plan.Paced.Mode.extra]; omega

noncomputable def cadence47 : Cadence (9655/10000) :=
  certify budget47 138 47 31 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by norm_num [budget47]) (by decide)

private def budget44 : Budget where
  w := 3000
  mode := .full
  N := 106
  b := 21
  B := 23
  width := Or.inl (by decide)
  lift := by decide
  room := by decide
  starts := by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega
  time := by intro R hR Q hQ; norm_num [Plan.Paced.Mode.extra]; omega

noncomputable def cadence44 : Cadence (9655/10000) :=
  certify budget44 181 44 29 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by norm_num [budget44]) (by decide)

private def budget39 : Budget where
  w := 2000
  mode := .full
  N := 180
  b := 12
  B := 13
  width := Or.inl (by decide)
  lift := by decide
  room := by decide
  starts := by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega
  time := by intro R hR Q hQ; norm_num [Plan.Paced.Mode.extra]; omega

noncomputable def cadence39 : Cadence (9655/10000) :=
  certify budget39 460 39 34 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by apply tenth _ 46; norm_num [budget39]) (by decide)

private def budget38 : Budget where
  w := 1700
  mode := .full
  N := 178
  b := 11
  B := 12
  width := Or.inl (by decide)
  lift := by decide
  room := by decide
  starts := by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega
  time := by intro R hR Q hQ; norm_num [Plan.Paced.Mode.extra]; omega

noncomputable def cadence38 : Cadence (9655/10000) :=
  certify budget38 500 38 34 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by apply tenth _ 50; norm_num [budget38]) (by decide)

/-- Each pair gives a shortcut coefficient and a power of the target.
The ordinary coefficient is 137/84 times the shortcut coefficient. -/
theorem earlier_clocks (h : UniformRate) (C : ℕ) (a : ℝ)
    (pair : (C,a) ∈ ([(59,1012/20000), (55,1011/20000), (47,1008/20000),
      (44,100631/2000000), (39,1003/20000), (38,2503/50000)] : List (ℕ × ℝ))) :
    ∃ K : ℝ, 0 < K ∧ ∀ B > 0, ∀ X : ℕ,
      (stalled C B X).card * (B:ℝ)^a ≤ K * X := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at pair
  rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact paced_power h cadence59 rfl _ (by norm_num)
      (by change _ + 1/((20000:ℕ):ℝ) ≤ _; norm_num)
  · exact paced_power h cadence55 rfl _ (by norm_num)
      (by change _ + 1/((10000:ℕ):ℝ) ≤ _; norm_num)
  · exact paced_power h cadence47 rfl _ (by norm_num)
      (by change _ + 1/((4000:ℕ):ℝ) ≤ _; norm_num)
  · exact paced_power h cadence44 rfl _ (by norm_num)
      (by change _ + 1/((3000:ℕ):ℝ) ≤ _; norm_num)
  · exact paced_power h cadence39 rfl _ (by norm_num)
      (by change _ + 1/((2000:ℕ):ℝ) ≤ _; norm_num)
  · exact paced_power h cadence38 rfl _ (by norm_num)
      (by change _ + 1/((1700:ℕ):ℝ) ≤ _; norm_num)

end Collatz.Barrier.Strong.X
