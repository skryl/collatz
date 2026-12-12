import Collatz.AdditivePairDeadline

/-!
# Almost every sum is a sum of two early starts
-/

namespace Collatz.Additive

open Finset Filter Topology Mean Passage
open scoped Classical

open Clock

/-- A mean absolute limit entails a density-one statement at each tolerance. -/
theorem density_close {f : ℕ → ℝ} {c : ℝ}
    (h : Tendsto (fun N => avg N (fun k => |f k-c|)) atTop (𝓝 0))
    {P : ℕ → Prop} {ε : ℝ} (he : 0 < ε) (hp : ∀ k, |f k-c| < ε → P k) :
    HasDensity P 1 := by
  have hz : HasDensity (fun k => ¬P k) 0 := by
    rw [density_iff]
    have hh := h.div_const ε
    rw [zero_div] at hh
    refine squeeze_zero (fun N => (avg_bound N _ (flag_bound _)).1) (fun N => ?_) hh
    unfold avg
    rw [div_right_comm]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    rw [sum_div]
    apply sum_le_sum
    intro k _
    unfold flag
    split
    · rename_i hk
      rw [le_div_iff₀ he,one_mul]
      exact le_of_not_gt (mt (hp k) hk.2)
    · positivity
  simpa only [not_not,sub_zero] using hz.compl

theorem early_pairs (t z : ℝ) :
    HasDensity (fun k => ∃ i j, i+j=k ∧
      (0 < i ∧ Deadline.By (rounded 1 1 t (k+1)) 1 i) ∧
      (0 < j ∧ Deadline.By (rounded 1 1 z (k+1)) 1 j)) 1 := by
  obtain ⟨h,hp,hu,_,hd,_⟩ := subcritical_coverage
  have hh : h ∈ Set.Icc (0:ℝ) 1 := ⟨hp.le,hu⟩
  have hl := pair_clock ordinary positive_rates.1 hh hd
    (rounded_cutoff positive_rates.1 t) (rounded_cutoff positive_rates.1 z)
  have ht := gaussian_positive ordinary.nontrivial t
  have hz := gaussian_positive ordinary.nontrivial z
  have hc : 0 < (h * gaussian 1 1 t) * (h * gaussian 1 1 z) := by positivity
  refine density_close hl hc ?_
  intro k hk
  let E := fun l => Deadline.By l 1
  let u := rounded 1 1 t (k+1)
  let v := rounded 1 1 z (k+1)
  have hpos : 0 < pairAvg k (hit E u) (hit E v) := by
    change |pairAvg k (hit E u) (hit E v) - _| < _ at hk
    linarith only [(abs_lt.mp hk).1]
  have hp' {i l : ℕ} (hi : E l i) : 0 < i := by
    by_contra! hh'
    rw [show i=0 by omega] at hi
    exact ordinary.zero ((ordinary.event _ _).mp hi).1
  by_contra hn
  have hs : ∑ i ∈ range (k+1), hit E u i * hit E v (k-i) = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [mem_range] at hi
    by_cases h₁ : E u i
    · have h₂ : ¬E v (k-i) := fun h₂ =>
        hn ⟨i,k-i,by omega,⟨hp' h₁,h₁⟩,⟨hp' h₂,h₂⟩⟩
      simp [hit,h₂]
    · simp [hit,h₁]
  unfold pairAvg avg at hpos
  rw [hs,zero_div] at hpos
  exact lt_irrefl _ hpos

end Collatz.Additive
