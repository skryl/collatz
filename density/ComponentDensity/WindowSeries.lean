import ComponentDensity.WeightBridge
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Counting the weighted sum on binary intervals

A prefix estimate is needed only at powers of two. We count the
interval [2^j,2^(j+1)) using the upper endpoint. We then group
4^b ≤ j < 4^(b+1) and 2^k ≤ b < 2^(k+1).
-/
namespace Collatz

open Finset
open scoped Classical

noncomputable def prefixWeight (E : ℕ → Prop) (j : ℕ) :=
  ∑ n ∈ range (2^j), weightedReciprocal E n

def WindowRate (E : ℕ → Prop) (s : ℝ) : Prop :=
  ∃ C K : ℕ, ∀ k : ℕ, K≤k → ∀ b : ℕ, 2^k≤b → ∀ j : ℕ, 4^b≤j →
    (2:ℝ)^b * 2^k * (k:ℝ)^s * tally E 0 (2^j) ≤ C*(2:ℝ)^j

private theorem upper_block {E : ℕ → Prop} {j b : ℕ} (hj : 4^b≤j) (d : ℕ) :
    (∑ i ∈ range d, weightedReciprocal E (2^j+i)) ≤
      unitWeight b / 2^j * (tally E (2^j) d : ℝ) := by
  induction d with
  | zero => simp [tally]
  | succ d ih =>
    rw [sum_range_succ,tally_add _ _ d 1,tally_one,Nat.cast_add,mul_add]
    refine add_le_add ih ?_
    by_cases hn : E (2^j+d)
    · rw [ite_eq_left hn,Nat.cast_one,mul_one,weightedReciprocal,reciprocal,
        ite_eq_left hn,← mul_div_assoc,mul_one]
      have he : b≤sizeBin (2^j+d) := by
        by_contra! h
        have hx := (sizeBin_lt (2^j+d)).trans_le (weightCut_mono h.le)
        have ha : weightCut b ≤ 2^j := Nat.pow_le_pow_right (by decide) hj
        omega
      refine div_le_div₀ (unitWeight_pos _).le (unitWeight_mono he) (by positivity) ?_
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) d]
    · simp [weightedReciprocal,reciprocal,hn]

theorem prefixWeight_step (E : ℕ → Prop) {j b : ℕ} (hj : 4^b≤j) :
    prefixWeight E (j+1) ≤ prefixWeight E j+
      unitWeight b/2^j * (tally E 0 (2^(j+1)) : ℝ) := by
  unfold prefixWeight
  rw [show (2:ℕ)^(j+1)=2^j+2^j by rw [Nat.pow_succ];omega,sum_range_add]
  apply add_le_add le_rfl
  apply le_trans (upper_block hj _)
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (unitWeight_pos _).le (by positivity))
  rw [tally_add,Nat.zero_add]
  exact_mod_cast Nat.le_add_left _ _

theorem step_interval {f : ℕ → ℝ} {u v : ℕ} {p : ℝ} (hu : u≤v) (hp : 0≤p)
    (h : ∀ j, u≤j → j<v → f (j+1)≤f j+p) : f v≤f u+v*p := by
  induction v, hu using Nat.le_induction with
  | base => exact le_add_of_nonneg_right (by positivity)
  | succ v hv ih =>
    have he := h v hv (by omega)
    have hl := ih (fun j hj hj' => h j hj (by omega))
    push_cast; linarith only [he,hl]

private theorem prefix_arith {b k j C : ℕ} {s t : ℝ} (hk : 0<k)
    (h : (2:ℝ)^b * 2^k * (k:ℝ)^s * t ≤ C*(2:ℝ)^(j+1)) :
    unitWeight b/(2:ℝ)^j * t ≤
      2*C*tilt b/((4:ℝ)^b*2^k*(k:ℝ)^s) := by
  have h₁ : (4:ℝ)^b = 2^b*2^b := by rw [← mul_pow];norm_num
  have hp : 0<(k:ℝ)^s := Real.rpow_pos_of_pos (by positivity) _
  rw [unitWeight,h₁]
  rw [pow_succ] at h
  have hw := mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ)≤tilt b)
  field_simp
  linarith only [hw]

theorem grouped_prefix {E : ℕ → Prop} {b k C : ℕ} {s : ℝ} (hk : 0<k)
    (h : ∀ j : ℕ, 4^b≤j →
      (2:ℝ)^b * 2^k * (k:ℝ)^s * tally E 0 (2^j) ≤ C*(2:ℝ)^j) :
    prefixWeight E (4^(b+1)) ≤ prefixWeight E (4^b)+
      8*C*tilt b/((2:ℝ)^k*(k:ℝ)^s) := by
  let p := 2*(C:ℝ)*tilt b/((4:ℝ)^b*2^k*(k:ℝ)^s)
  have he (j : ℕ) (hj : 4^b≤j) (_ : j<4^(b+1)) : prefixWeight E (j+1)≤prefixWeight E j+p :=
    le_trans (prefixWeight_step E hj)
      (add_le_add le_rfl (prefix_arith hk (h (j+1) (by omega))))
  apply le_trans (step_interval (Nat.pow_le_pow_right (by decide) (by omega))
    (by unfold p; positivity) he)
  apply add_le_add le_rfl
  unfold p
  push_cast
  rw [pow_succ]
  exact le_of_eq (by field_simp;ring)

end Collatz
