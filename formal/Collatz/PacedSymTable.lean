import Collatz.PacedSym
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Trading a small amount of exponent for an earlier deadline

For each calibrated schedule with extra rank allowance `R / w`,
the power of the target drops by at most `1 / w`. The original
clock corresponds to `w = 0` using division by zero in Lean.
-/

namespace Collatz.Barrier.Strong.Sym

open Finset Plan.Paced
open scoped Classical

private theorem upper_price (c : Budget) (hw : 750 ≤ c.w) :
    c.price (964898/1000000) ≤ 9659067/10000000 := by
  have hp : (0:ℝ) < c.w := by exact_mod_cast (show 0 < c.w by omega)
  have hl : (750:ℝ) ≤ c.w := by exact_mod_cast hw
  have h : (2:ℝ)^(1/(c.w:ℝ)) ≤ 100093/100000 := by
    apply (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (show 1/(c.w:ℝ) ≤ 1/750 by gcongr)).trans
    apply le_of_pow_le_pow_left₀ (by decide : 750 ≠ 0) (by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show (1/750:ℝ) * (750:ℕ) = 1 by norm_num, Real.rpow_one]
    have h₁ : (10718/10000:ℝ) ≤ (100093/100000:ℝ)^75 := by norm_num
    apply le_trans (b := (10718/10000:ℝ)^10) (by norm_num)
    rw [show 750 = 75*10 by decide, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) h₁ _
  unfold Budget.price
  linarith only [h]

private theorem lower_price (c : Budget) (hw : 750 ≤ c.w) :
    964898/1000000 * (1 + 693/1000/c.w) ≤ c.price (964898/1000000) := by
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

private theorem row (h : UniformRate) (w N b B V j C : ℕ) (a : ℝ)
    (bounds : 750 ≤ w ∧ 30 ≤ N ∧ 30*w + 320*N ≤ w*N ∧ 2 ≤ B ∧ 33 ≤ C ∧ C ≤ 128 ∧ B+9 ≤ C ∧ N ≤ 2*V)
    (start : ∀ R ≥ 10000000, 14^b*(2*R/N+reserve .symmetric w R) ≤ 15^b*reserve .symmetric w R)
    (time : ∀ R ≥ 10000000, ∀ Q ≤ R+2*R/N, b*(Q+Q/6) ≤ B*R)
    (hl : (9659067/10000000:ℝ)^(V+1) ≤ (964898/1000000 * (1+693/1000/(w:ℝ)))^V)
    (ht : let A := (V+1)*N
          let E := 2*V-N
          (C-10)*E*10^j ≤ 10*A*9^j ∧
          9*A*9^j ≤ (C-10)*E*10^j ∧
          ((j+1)*A+B*(V*N))*9^j ≤ C*A*9^j + (C-10)*E*10^j)
    (ha : 0 < a ∧ a + 1/(w:ℝ) ≤ 1031/20000) :
    ∃ K : ℝ, 0 < K ∧ ∀ B > 0, ∀ X : ℕ,
      (stalled C B X).card * (B:ℝ)^a ≤ K * X := by
  obtain ⟨hw, hn, hn', hb, h₁, h₂, h₃, h₄⟩ := bounds
  let c : Budget := ⟨.symmetric,w,N,b,B,Or.inl hw,⟨hn,Or.inr hn'⟩,hb,start,time⟩
  let s : Cadence (964898/1000000) :=
    ⟨c,V,C,h₁,h₂,h₃,h₄,by norm_num,upper_price c hw,
      hl.trans (pow_le_pow_left₀ (by positivity) (lower_price c hw) _),j,ht⟩
  exact paced_power h s rfl a ha.1 ha.2

set_option exponentiation.threshold 512 in
set_option maxHeartbeats 1500000 in
/-- Earlier ordinary deadlines at successively smaller certified exponents.
The first coordinate is the shortcut coefficient, multiplied by 137/84
in the ordinary bound. -/
theorem earlier_clocks (h : UniformRate) (C : ℕ) (a : ℝ)
    (pair : (C,a) ∈ ([(33,50531/1000000),(34,50623/1000000),(35,50712/1000000),(36,50787/1000000),
      (37,50862/1000000),(38,50923/1000000),(39,50998/1000000),(40,51043/1000000),
      (41,51104/1000000),(42,51153/1000000),(43,51203/1000000),(44,51235/1000000),
      (45,51281/1000000),(46,51307/1000000),(47,51359/1000000),(48,51393/1000000),
      (49,51415/1000000),(50,51432/1000000),(51,51469/1000000),(52,51494/1000000),
      (53,51511/1000000),(54,51521/1000000)] : List (ℕ × ℝ))) :
    ∃ K : ℝ, 0 < K ∧ ∀ B > 0, ∀ X : ℕ,
      (stalled C B X).card * (B:ℝ)^a ≤ K * X := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at pair
  rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact row h 982 49 14 17 102 25 33 _ (by decide)
      (by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega)
      (by intros; omega) (by norm_num) (by decide) (by norm_num)
  · exact row h 1079 52 14 17 86 26 34 _ (by decide)
      (by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega)
      (by intros; omega) (by norm_num) (by decide) (by norm_num)
  · exact row h 1194 41 17 21 74 23 35 _ (by decide)
      (by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega)
      (by intros; omega) (by norm_num) (by decide) (by norm_num)
  · exact row h 1311 44 17 21 67 24 36 _ (by decide)
      (by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega)
      (by intros; omega) (by norm_num) (by decide) (by norm_num)
  · exact row h 1454 44 18 22 61 24 37 _ (by decide)
      (by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega)
      (by intros; omega) (by norm_num) (by decide) (by norm_num)
  · exact row h 1595 46 18 22 56 25 38 _ (by decide)
      (by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega)
      (by intros; omega) (by norm_num) (by decide) (by norm_num)
  · exact row h 1812 38 21 26 52 22 39 _ (by decide)
      (by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega)
      (by intros; omega) (by norm_num) (by decide) (by norm_num)
  · exact row h 1973 41 21 26 50 23 40 _ (by decide)
      (by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega)
      (by intros; omega) (by norm_num) (by decide) (by norm_num)
  · exact row h 2243 40 22 27 47 23 41 _ (by decide)
      (by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega)
      (by intros; omega) (by norm_num) (by decide) (by norm_num)
  · exact row h 2519 43 22 27 45 24 42 _ (by decide)
      (by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega)
      (by intros; omega) (by norm_num) (by decide) (by norm_num)
  · exact row h 2882 36 25 31 43 21 43 _ (by decide)
      (by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega)
      (by intros; omega) (by norm_num) (by decide) (by norm_num)
  · exact row h 3175 38 25 31 41 22 44 _ (by decide)
      (by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega)
      (by intros; omega) (by norm_num) (by decide) (by norm_num)
  · exact row h 3718 38 26 32 40 22 45 _ (by decide)
      (by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega)
      (by intros; omega) (by norm_num) (by decide) (by norm_num)
  · exact row h 4116 34 28 35 39 20 46 _ (by decide)
      (by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega)
      (by intros; omega) (by norm_num) (by decide) (by norm_num)
  · exact row h 5236 35 29 36 38 20 47 _ (by decide)
      (by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega)
      (by intros; omega) (by norm_num) (by decide) (by norm_num)
  · exact row h 6370 35 30 37 37 20 48 _ (by decide)
      (by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega)
      (by intros; omega) (by norm_num) (by decide) (by norm_num)
  · exact row h 7408 37 30 37 36 21 49 _ (by decide)
      (by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega)
      (by intros; omega) (by norm_num) (by decide) (by norm_num)
  · exact row h 8475 32 33 41 36 18 50 _ (by decide)
      (by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega)
      (by intros; omega) (by norm_num) (by decide) (by norm_num)
  · exact row h 12346 34 33 41 35 20 51 _ (by decide)
      (by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega)
      (by intros; omega) (by norm_num) (by decide) (by norm_num)
  · exact row h 17858 34 34 42 34 20 52 _ (by decide)
      (by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega)
      (by intros; omega) (by norm_num) (by decide) (by norm_num)
  · exact row h 25642 36 34 42 34 21 53 _ (by decide)
      (by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega)
      (by intros; omega) (by norm_num) (by decide) (by norm_num)
  · exact row h 34483 32 36 45 33 18 54 _ (by decide)
      (by intro R hR; norm_num [reserve,Plan.Paced.Mode.divisor]; omega)
      (by intros; omega) (by norm_num) (by decide) (by norm_num)

end Collatz.Barrier.Strong.Sym
