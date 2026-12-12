import Collatz.Mean
import Collatz.PassageRows

/-!
# Varying the endpoint of the average

The cost of moving the right endpoint is bounded by the relative
size of the difference between the two intervals.
-/

namespace Collatz.Mean

open Collatz.Passage Finset

theorem endpoint_diff {B : ℕ} {f : ℕ → ℝ} (hf : Label B f)
    {m n : ℕ} (h : m ≤ n) : |avg n f - avg m f| ≤ ((n-m : ℕ) : ℝ) / n := by
  by_cases hn : n = 0
  · have hm := Nat.eq_zero_of_le_zero (hn ▸ h)
    simp [hn, hm]
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [abs_le]
  refine ⟨?_, sub_le_iff_le_add'.mpr (avg_truncate n m f hf.bound h)⟩
  have ha : (m:ℝ)*avg m f ≤ n*avg n f := by
    have hat (k : ℕ) : (k:ℝ) * avg k f = ∑ i ∈ range k, f i := by
      by_cases he : k = 0
      · simp [he]
      exact mul_div_cancel₀ _ (by exact_mod_cast he)
    rw [hat, hat]
    exact sum_le_sum_of_subset_of_nonneg (range_mono h) fun i _ _ => (hf.bound i).1
  have hm := mul_le_mul_of_nonneg_left (hf.avg m).2 (Nat.cast_nonneg (α := ℝ) (n-m))
  rw [neg_le, le_div_iff₀ hp]
  rw [Nat.cast_sub h] at hm ⊢
  linarith only [ha, hm]

theorem endpoint_ratio {B : ℕ} {f : ℕ → ℝ} (hf : Label B f)
    {m n : ℕ} (hm : 0 < m) (h : m ≤ n) {ε : ℝ} (he : 0 ≤ ε)
    (hr : (n:ℝ) ≤ (1+ε)*m) : |avg n f - avg m f| ≤ ε := by
  apply (endpoint_diff hf h).trans
  rw [Nat.cast_sub h, div_le_iff₀ (by exact_mod_cast hm.trans_le h : (0:ℝ) < n)]
  have h' : (m:ℝ) ≤ n := by exact_mod_cast h
  linarith only [hr, mul_le_mul_of_nonneg_left h' he]

theorem endpoint_block {B : ℕ} {f : ℕ → ℝ} (hf : Label B f)
    {M q n : ℕ} (hM : 0 < M) (hq : 0 < q) (hl : q*M ≤ n) (hu : n < q*(M+1)) :
    |avg n f - avg (q*M) f| ≤ 1/(M:ℝ) := by
  apply (endpoint_diff hf hl).trans
  have hp := (Nat.mul_pos hq hM).trans_le hl
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  rw [Nat.mul_succ] at hu
  exact_mod_cast (Nat.mul_le_mul_right M (show n-q*M ≤ q by omega)).trans hl

end Collatz.Mean
