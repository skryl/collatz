import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A convex certificate for the inverse correction tail
-/

namespace Collatz.Cut.Tail

open Finset Function Filter
open scoped Classical

private noncomputable def term (w c d t : ℝ) := w / (c + d*t)^2

private theorem convex_term (w c d l r : ℝ) (hw : 0 ≤ w)
    (hp : ∀ t ∈ Set.Icc l r, 0 < c+d*t) : ConvexOn ℝ (Set.Icc l r) (term w c d) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy a b ha hb hab
  have hc := (convexOn_zpow (𝕜:=ℝ) (-2)).2 (hp x hx) (hp y hy) ha hb hab
  simp only [smul_eq_mul] at hc ⊢
  have h : a*(c+d*x)+b*(c+d*y) = c+d*(a*x+b*y) := by
    linarith only [congrArg (fun v => v*c) hab]
  rw [h] at hc
  simp only [zpow_neg, zpow_ofNat] at hc
  unfold term
  simp only [div_eq_mul_inv]
  linarith only [mul_le_mul_of_nonneg_left hc hw]

private noncomputable def rest : ℝ → ℝ :=
  term 3 4 (-13) + term 3 8 (-49) + term 3 16 (-121) +
    term 3 32 (-265) + term 1 32 (-288)

private theorem convex_rest {l r : ℝ} (hr : r ≤ 1/15) :
    ConvexOn ℝ (Set.Icc l r) rest := by
  unfold rest
  refine ConvexOn.add (ConvexOn.add (ConvexOn.add (ConvexOn.add ?_ ?_) ?_) ?_) ?_ <;>
    apply convex_term <;> first | (intro t ht; linarith [ht.2]) | norm_num

private theorem small_t {t : ℝ} (h₁ : 0 ≤ t) (h₂ : t ≤ 1/20) :
    (term 3 2 5 + rest) t ≤ 1 := by
  have hc : ConvexOn ℝ (Set.Icc 0 (1/20)) (term 3 2 5 + rest) :=
    (convex_term _ _ _ _ _ (by norm_num) (fun t ht => by linarith [ht.1])).add
      (convex_rest (by norm_num))
  apply (hc.le_max_of_mem_Icc (x:=0) (y:=1/20) (by norm_num) (by norm_num)
    ⟨h₁,h₂⟩).trans
  norm_num [rest,term]

private theorem large_t {t : ℝ} (h₁ : 1/20 ≤ t) (h₂ : t ≤ 1/15) :
    (term (1/675) 0 1 + rest) t ≤ 1 := by
  have hc : ConvexOn ℝ (Set.Icc (1/20) (1/15)) (term (1/675) 0 1 + rest) :=
    (convex_term _ _ _ _ _ (by norm_num) (fun t ht => by linarith [ht.1])).add
      (convex_rest le_rfl)
  apply (hc.le_max_of_mem_Icc (x:=1/20) (y:=1/15) (by norm_num) (by norm_num)
    ⟨h₁,h₂⟩).trans
  norm_num [rest,term]

/-- A uniform tail majorant. The constant cap uses the fact that a
nonempty inverse word requires a unit root. -/
noncomputable def price (x : ℝ) := min (2/3) (150/(4*x+9)^2)

noncomputable def child (x : ℝ) (e : ℕ) := ((2:ℝ)^e*x-1)/3

theorem price_nonneg (x : ℝ) : 0 ≤ price x := by unfold price; positivity

theorem price_cap {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 3/2) : price x = 2/3 := by
  unfold price
  apply min_eq_left
  rw [le_div_iff₀ (by positivity)]
  nlinarith only [hx,hu, mul_nonneg hx (sub_nonneg.mpr hu)]

theorem price_tail (x : ℝ) (e : ℕ) :
    price (child x e)/3 ≤ 450/((2:ℝ)^e*(4*x)+23)^2 := by
  apply (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num : (0:ℝ) ≤ 3)).trans
  rw [show 4*child x e+9 = (2^e*(4*x)+23)/3 by unfold child; ring]
  rw [div_pow,div_div_eq_mul_div]
  ring_nf
  exact le_rfl

private theorem scale_term {x : ℝ} (hx : 0 ≤ x) (w c d : ℝ) :
    150/(4*x+9)^2 * term w c d (1/(4*x+9)) = 150*w/(c*(4*x+9)+d)^2 := by
  unfold term
  rw [div_mul_div_comm, ← mul_pow, mul_add, mul_comm (4*x+9) c,
    mul_left_comm (4*x+9) d, mul_one_div_cancel (by positivity), mul_one]

private theorem tail_fee {x : ℝ} (hx : 0 ≤ x) (e : ℕ) :
    price (child x e)/3 ≤
      150/(4*x+9)^2 * term 3 (2^e) (23-9*2^e) (1/(4*x+9)) := by
  rw [scale_term hx,show (2:ℝ)^e*(4*x+9)+(23-9*2^e)=2^e*(4*x)+23 by ring,
    show (150:ℝ)*3=450 by norm_num]
  exact price_tail x e

private theorem geometric_tail {x : ℝ} (hx : 0 < x) (n m : ℕ) :
    ∑ i ∈ range m, price (child x (n+i+1))/3 ≤ 150/((2:ℝ)^n*(4*x))^2 := by
  induction m generalizing n with
  | zero => simp only [range_zero, sum_empty]; positivity
  | succ m ih =>
    rw [sum_range_succ',Nat.add_zero]
    have ht : ∑ i ∈ range m, price (child x (n+(i+1)+1))/3 ≤
        150/((2:ℝ)^(n+1)*(4*x))^2 := by
      simpa only [show ∀ i, n+(i+1)+1 = n+1+i+1 from fun i => by omega] using ih (n+1)
    have hp : price (child x (n+1))/3 ≤ 450/((2:ℝ)^(n+1)*(4*x))^2 := by
      apply (price_tail x _).trans
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right (by norm_num)) _)
    apply (add_le_add ht hp).trans
    rw [pow_succ', mul_assoc, mul_pow]
    apply le_of_eq
    ring

set_option maxHeartbeats 600000 in
theorem scalar {x : ℝ} (hx : 3/2 ≤ x) (m : ℕ) :
    ∑ i ∈ range m, price (child x (i+1))/3 ≤ price x := by
  have hp : 0 < x := by linarith
  let t := 1/(4*x+9)
  let R := 150/(4*x+9)^2
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1/15 := by
    unfold t
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hr : 0 ≤ R := by unfold R; positivity
  have hh : R ≤ 2/3 := by
    unfold R
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hx,sq_nonneg (x-3/2)]
  rw [price,min_eq_right hh]
  have he : price (child x 1)/3 + R*rest t ≤ R := by
    rcases le_total t (1/20) with hlo|hhi
    · have hh₁ : price (child x 1)/3 ≤ R*term 3 2 5 t := by
        simpa only [show (2:ℝ)^1=2 by norm_num,
          show (23:ℝ)-9*2=5 by norm_num] using tail_fee hp.le 1
      apply (add_le_add_left hh₁ _).trans
      rw [← mul_add]
      exact mul_le_of_le_one_right hr (small_t ht.le hlo)
    · have hh₁ : price (child x 1)/3 ≤ R*term (1/675) 0 1 t := by
        unfold R t
        rw [scale_term hp.le]
        apply (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num : (0:ℝ) ≤ 3)).trans
        norm_num
      apply (add_le_add_left hh₁ _).trans
      rw [← mul_add]
      exact mul_le_of_le_one_right hr (large_t hhi ht')
  have hl : ∑ i ∈ range m, price (child x (5+i+1))/3 ≤ R*term 1 32 (-288) t := by
    unfold R t
    rw [scale_term hp.le,show 32*(4*x+9)+ -288=2^5*(4*x) by ring,mul_one]
    exact geometric_tail hp _ _
  have h₂ : price (child x 2)/3 ≤ R*term 3 4 (-13) t := by
    convert tail_fee hp.le 2 using 1; norm_num [R,t]
  have h₃ : price (child x 3)/3 ≤ R*term 3 8 (-49) t := by
    convert tail_fee hp.le 3 using 1; norm_num [R,t]
  have h₄ : price (child x 4)/3 ≤ R*term 3 16 (-121) t := by
    convert tail_fee hp.le 4 using 1; norm_num [R,t]
  have h₅ : price (child x 5)/3 ≤ R*term 3 32 (-265) t := by
    convert tail_fee hp.le 5 using 1; norm_num [R,t]
  refine le_trans (sum_le_sum_of_subset_of_nonneg
    (range_mono (Nat.le_add_left m 5)) (fun i _ _ => div_nonneg (price_nonneg _) (by norm_num))) ?_
  rw [sum_range_add]
  simp only [sum_range_succ,range_zero,sum_empty,zero_add]
  simp only [rest,Pi.add_apply,mul_add] at he
  change _ ≤ R
  linarith only [he,hl,h₂,h₃,h₄,h₅]

end Collatz.Cut.Tail
