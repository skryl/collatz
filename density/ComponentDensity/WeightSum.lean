import ComponentDensity.Weights

/-!
# Regrouping the exceptional series

Each label can occur in several of the prefixes used by the
integer criterion. The sum of their weights is bounded by 64
times the weight attached to the individual label.
-/
namespace Collatz

open Finset
open scoped Classical

noncomputable def highSeries (E : ℕ → Prop) (b : ℕ) :=
  unitWeight b * ∑ n ∈ range (highCut b), reciprocal E n

theorem highSeries_nonneg (E : ℕ → Prop) (b : ℕ) : 0≤highSeries E b :=
  mul_nonneg (unitWeight_pos _).le (sum_nonneg (fun _ _ => reciprocal_nonneg _ _))

theorem highCut_mono {i j : ℕ} (h : i≤j) : highCut i≤highCut j := by
  have e := Nat.pow_le_pow_right (by decide : 0<2) h
  have := Nat.mul_le_mul e e
  unfold highCut extent
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem high_weights (n B : ℕ) :
    (∑ b ∈ range B, if n<highCut b then unitWeight b else 0) ≤ 64*unitWeight (sizeBin n) := by
  let a := sizeBin n-4
  let f := fun b => if n<highCut b then unitWeight b else 0
  have hf (b : ℕ) : 0≤f b ∧ f b≤unitWeight b := by
    have := (unitWeight_pos b).le
    unfold f;split <;> simp_all
  have hz : (∑ b ∈ range a, f b)=0 := by
    refine sum_eq_zero (fun b hb => ?_)
    have he : ¬n<highCut b := fun h => by
      have hi := sizeBin_le.mpr (h.trans_le (highCut_between b).2)
      have := mem_range.mp hb
      unfold a at *
      omega
    simp [f,he]
  have ha : unitWeight a≤16*unitWeight (sizeBin n) :=
    le_trans (unitWeight_four a) (mul_le_mul_of_nonneg_left
      (unitWeight_mono (by unfold a;omega)) (by norm_num))
  calc
    _ ≤ ∑ b ∈ range (a+B), f b := sum_le_sum_of_subset_of_nonneg
      (range_mono (by omega)) (fun b _ _ => (hf b).1)
    _ = ∑ i ∈ range B, f (a+i) := by rw [sum_range_add,hz,zero_add]
    _ ≤ ∑ i ∈ range B, unitWeight (a+i) := sum_le_sum (fun _ _ => (hf _).2)
    _ ≤ 4*unitWeight a-4*unitWeight (a+B) := unitWeight_sum a B
    _ ≤ _ := by linarith only [ha,unitWeight_pos (a+B)]

theorem weighted_to_high {E : ℕ → Prop} (h : Summable (weightedReciprocal E)) :
    Summable (highSeries E) := by
  apply summable_of_sum_range_le (highSeries_nonneg _) (c := 64*∑' n, weightedReciprocal E n)
  intro B
  have he (b : ℕ) (hb : b∈range B) : highSeries E b =
      ∑ n ∈ range (highCut B), (if n<highCut b then unitWeight b else 0)*reciprocal E n := by
    have h₁ := highCut_mono (Nat.le_of_lt (mem_range.mp hb))
    have h₂ : (range (highCut B)).filter (fun n => n<highCut b) = range (highCut b) := by
      ext n
      simp only [mem_filter,mem_range]
      omega
    unfold highSeries
    rw [← h₂,mul_sum,sum_filter]
    exact sum_congr rfl (fun n _ => by split <;> simp)
  rw [sum_congr rfl he,sum_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left (h.sum_le_tsum (range (highCut B))
    (fun i _ => weighted_nonneg E i)) (by norm_num : (0:ℝ)≤64))
  rw [mul_sum]
  apply sum_le_sum
  intro n _
  rw [← sum_mul,weightedReciprocal,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (high_weights n B) (reciprocal_nonneg E n)

end Collatz
