import Collatz.AdditiveCenters

/-!
# Changing a threshold in each row of an additive equation
-/

namespace Collatz.Additive

open Finset Filter Topology Mean Passage
open scoped Classical

/-- A family comparable in the pointwise order, such as deadline tests. -/
def Nested {I : Type} (f : I → ℕ → ℝ) : Prop :=
  ∀ i j, (∀ n, f i n ≤ f j n) ∨ (∀ n, f j n ≤ f i n)

theorem avg_mul_total (N : ℕ) (f : ℕ → ℝ) :
    (N:ℝ)*avg N f = ∑ i ∈ range N, f i := by
  cases N with
  | zero => simp
  | succ N =>
    unfold avg
    field_simp

theorem Nested.cost {I : Type} {f : I → ℕ → ℝ} (hf : Nested f) (N : ℕ) (i j : I) :
    (∑ n ∈ range N, |f i n-f j n|) = (N:ℝ)*|avg N (f i)-avg N (f j)| := by
  have hN : |(N:ℝ)| = (N:ℝ) := abs_of_nonneg (Nat.cast_nonneg N)
  rw [← show |(N:ℝ)* (avg N (f i) - avg N (f j))| =
        (N:ℝ)*|avg N (f i)-avg N (f j)| by rw [abs_mul,hN],
      mul_sub,avg_mul_total,avg_mul_total]
  rcases hf i j with h | h
  · simp_rw [abs_of_nonpos (sub_nonpos.mpr (h _))]
    rw [sum_neg_distrib,sum_sub_distrib]
    have hs := sum_le_sum (s := range N) fun n _ => h n
    rw [abs_of_nonpos (sub_nonpos.mpr hs)]
  · simp_rw [abs_of_nonneg (sub_nonneg.mpr (h _))]
    rw [sum_sub_distrib]
    have hs := sum_le_sum (s := range N) fun n _ => h n
    rw [abs_of_nonneg (sub_nonneg.mpr hs)]

/-- Two-variable weighted count for one target, with a box cutoff. -/
noncomputable def pairWeight (N a b r t : ℕ) (f g : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range N, ∑ j ∈ range N, if a*i+b*j+r=t then f i*g j else 0

theorem pairWeight_swap (N a b r t : ℕ) (f g : ℕ → ℝ) :
    pairWeight N a b r t f g = pairWeight N b a r t g f := by
  unfold pairWeight
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  rw [add_comm (a*i),mul_comm (f i)]

theorem pairWeight_left (N a b r t : ℕ) (hb : 0 < b)
    (f f' g : ℕ → ℝ) (hg : ∀ n, g n ∈ Set.Icc (0:ℝ) 1) :
    |pairWeight N a b r t f g - pairWeight N a b r t f' g| ≤
      ∑ i ∈ range N, |f i-f' i| := by
  unfold pairWeight
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun i _ => ?_
  rw [← sum_sub_distrib]
  by_cases hx : ∃ j ∈ range N, a*i+b*j+r=t
  · obtain ⟨j,hj,he⟩ := hx
    rw [sum_eq_single_of_mem j hj]
    · rw [ite_eq_left he,ite_eq_left he,← sub_mul,abs_mul,abs_of_nonneg (hg j).1]
      exact mul_le_of_le_one_right (abs_nonneg _) (hg j).2
    · intro k _ hk
      have hn : a*i+b*k+r ≠ t := fun h =>
        hk (Nat.eq_of_mul_eq_mul_left hb (by omega))
      rw [ite_eq_right hn,ite_eq_right hn,sub_self]
  · rw [sum_eq_zero,abs_zero]
    · positivity
    · intro j hj
      have hn : a*i+b*j+r ≠ t := fun h => hx ⟨j,hj,h⟩
      rw [ite_eq_right hn,ite_eq_right hn,sub_self]

theorem pairWeight_one (N a b r t : ℕ) (hb : 0 < b) :
    |pairWeight N a b r t 1 1| ≤ (N:ℝ) := by
  have h := pairWeight_left N a b r t hb 1 0 1 (fun _ => ⟨zero_le_one,le_rfl⟩)
  have hz : pairWeight N a b r t 0 1 = 0 := by simp [pairWeight]
  simpa only [hz,sub_zero,Pi.one_apply,Pi.zero_apply,abs_one,sum_const,card_range,
    nsmul_eq_mul,mul_one] using h

theorem abs_product_gap {a b c d : ℝ} (hb : b ∈ Set.Icc (0:ℝ) 1)
    (hc : c ∈ Set.Icc (0:ℝ) 1) : |a*b-c*d| ≤ |a-c|+|b-d| := by
  rw [show a*b-c*d = (a-c)*b+(b-d)*c by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_of_nonneg hb.1, abs_of_nonneg hc.1]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hb.2)
    (mul_le_of_le_one_right (abs_nonneg _) hc.2)

/-- Absolute error in a row after centering both weights. -/
noncomputable def pairGap (N a b r t : ℕ) (f g : ℕ → ℝ) : ℝ :=
  |pairWeight N a b r t f g - avg N f * avg N g * pairWeight N a b r t 1 1|

theorem Nested.gap {I J : Type} {f : I → ℕ → ℝ} {g : J → ℕ → ℝ}
    (hf : Nested f) (hg : Nested g)
    (hF : ∀ i n, f i n ∈ Set.Icc (0:ℝ) 1) (hG : ∀ j n, g j n ∈ Set.Icc (0:ℝ) 1)
    (N a b r t : ℕ) (ha : 0 < a) (hb : 0 < b) (i i' : I) (j j' : J) :
    pairGap N a b r t (f i) (g j) ≤ pairGap N a b r t (f i') (g j') +
      2*N*(|avg N (f i)-avg N (f i')|+|avg N (g j)-avg N (g j')|) := by
  have h₁ := pairWeight_left N a b r t hb (f i) (f i') (g j) (hG _)
  have h₂ := pairWeight_left N b a r t ha (g j) (g j') (f i') (hF _)
  rw [hf.cost] at h₁
  rw [pairWeight_swap,pairWeight_swap N b a r t (g j'),hg.cost] at h₂
  have h₃ := mul_le_mul (abs_product_gap (a := avg N (f i)) (d := avg N (g j'))
      (avg_bound N _ (hG j)) (avg_bound N _ (hF i')))
    (pairWeight_one N a b r t hb) (abs_nonneg _) (by positivity)
  rw [← abs_mul, sub_mul] at h₃
  unfold pairGap
  rw [abs_le]
  have h₄ := abs_le.mp (le_refl |pairWeight N a b r t (f i') (g j') -
    avg N (f i') * avg N (g j') * pairWeight N a b r t 1 1|)
  constructor <;> linarith only [abs_le.mp h₁,abs_le.mp h₂,abs_le.mp h₃,h₄]

end Collatz.Additive
