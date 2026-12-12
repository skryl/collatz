import Collatz.AdditivePairDiagonal

/-!
# Center both terms on the interval determined by the sum
-/

namespace Collatz.Additive

open Finset Filter Topology Mean Passage
open scoped Classical

/-- The mean product on `i+j=t`, including both endpoints. -/
noncomputable def pairAvg (t : ℕ) (f g : ℕ → ℝ) : ℝ :=
  avg (t+1) fun i => f i*g (t-i)

theorem pairWeight_local {N t : ℕ} (ht : t < N) (f g : ℕ → ℝ) :
    pairWeight N 1 1 0 t f g = ((t+1:ℕ):ℝ) * pairAvg t f g := by
  unfold pairWeight pairAvg
  rw [avg_mul_total]
  simp only [one_mul,add_zero]
  calc
    _ = ∑ i ∈ range (t+1), ∑ j ∈ range N, if i+j=t then f i*g j else 0 := by
      symm
      refine sum_subset (range_mono (by omega)) ?_
      intro i _ hi
      simp only [mem_range] at hi
      exact sum_eq_zero fun j _ => ite_eq_right (by omega)
    _ = _ := by
      refine sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      rw [sum_eq_single_of_mem (t-i) (mem_range.mpr (by omega))]
      · exact ite_eq_left (by omega)
      · exact fun j _ hj => ite_eq_right (by omega)

theorem avg_unit {N : ℕ} (hn : 0 < N) : avg N 1 = 1 := by
  simp [avg,hn.ne']

theorem pairWeight_unit {N t : ℕ} (ht : t < N) (f : ℕ → ℝ) :
    pairWeight N 1 1 0 t f 1 = ((t+1:ℕ):ℝ) * avg (t+1) f := by
  simp [pairWeight_local ht,pairAvg]

theorem pairGap_unit {N t : ℕ} (ht : t < N) (f : ℕ → ℝ) :
    pairGap N 1 1 0 t f 1 = ((t+1:ℕ):ℝ) * |avg (t+1) f - avg N f| := by
  unfold pairGap
  rw [pairWeight_unit ht,pairWeight_unit ht,avg_unit (show 0 < N by omega),
    avg_unit (Nat.succ_pos _),mul_one,mul_one,mul_comm (avg N f),
    ← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]

theorem pairGap_swap (N t : ℕ) (f g : ℕ → ℝ) :
    pairGap N 1 1 0 t f g = pairGap N 1 1 0 t g f := by
  unfold pairGap
  rw [pairWeight_swap,mul_comm (avg N f)]

noncomputable def localGap (t : ℕ) (f g : ℕ → ℝ) : ℝ :=
  |pairAvg t f g - avg (t+1) f * avg (t+1) g|

theorem localGap_bound (t : ℕ) {f g : ℕ → ℝ} (hf : ∀ n, f n ∈ Set.Icc (0:ℝ) 1)
    (hg : ∀ n, g n ∈ Set.Icc (0:ℝ) 1) :
    localGap t f g ∈ Set.Icc (0:ℝ) 1 := by
  have hmul {a b : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) :
      a*b ∈ Set.Icc (0:ℝ) 1 :=
    ⟨mul_nonneg ha.1 hb.1,(mul_le_of_le_one_right ha.1 hb.2).trans ha.2⟩
  have h₁ : pairAvg t f g ∈ Set.Icc (0:ℝ) 1 :=
    avg_bound _ _ fun i => hmul (hf i) (hg (t-i))
  have h₂ := hmul (avg_bound (t+1) f hf) (avg_bound (t+1) g hg)
  exact ⟨abs_nonneg _, abs_le.mpr ⟨by linarith only [h₁.1,h₂.2],
    by linarith only [h₂.1,h₁.2]⟩⟩

theorem localGap_le {N t : ℕ} (ht : t < N) {f g : ℕ → ℝ}
    (hf : ∀ n, f n ∈ Set.Icc (0:ℝ) 1) (hg : ∀ n, g n ∈ Set.Icc (0:ℝ) 1) :
    ((t+1:ℕ):ℝ)*localGap t f g ≤
      pairGap N 1 1 0 t f g + (pairGap N 1 1 0 t f 1 + pairGap N 1 1 0 t g 1) := by
  rw [pairGap_unit ht,pairGap_unit ht,← mul_add]
  unfold pairGap localGap
  rw [pairWeight_local ht,pairWeight_unit ht,avg_unit (Nat.succ_pos _),mul_one,
    mul_comm (avg N f * avg N g),← mul_sub, abs_mul,abs_of_nonneg (Nat.cast_nonneg (t+1) : (0:ℝ) ≤ _),
    ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply (abs_sub_le _ (avg N f*avg N g) _).trans
  rw [abs_sub_comm (avg N f*avg N g)]
  exact add_le_add le_rfl (abs_product_gap (avg_bound _ _ hg) (avg_bound _ _ hf))

end Collatz.Additive
