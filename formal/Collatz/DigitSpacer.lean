import Collatz.DigitMass
import Collatz.DigitProduct

/-!
# Averaging digit tests over a variable spacer

Keep the tail and the middle block fixed. For each allowed spacer
length, put the unused bits at the front of the word. The front
block costs at most one, while each possible count in the spacer
has total mass at most two across all its lengths.
-/

namespace Collatz.Digit

open Finset

/-- Sum the block inequality over the total count, recording the
tail count as the shift of the digit tested on the first block. -/
theorem total_append (m n j : ℕ) :
    total (m+n) j ≤ ∑ b ∈ range (n+1), total m (b+j) * bias n b j := by
  refine le_trans (sum_le_sum fun p _ => bias_append m n p j) ?_
  simp only [total, sum_mul]
  rw [sum_comm, sum_comm (s := range (n+1))]
  apply sum_le_sum
  intro a ha
  rw [sum_comm]
  apply sum_le_sum
  intro b hb
  have hab : a+b ∈ range (m+n+1) := by
    simp only [mem_range] at ha hb ⊢
    omega
  rw [sum_ite_eq, ite_eq_left hab]

private theorem total_bound (m j : ℕ) : total m j ≤ 1 :=
  (sum_le_sum fun p _ => bias_le_mass m p j).trans_eq (mass_sum m)

private theorem total_suffix {N n : ℕ} (hn : n ≤ N) (j : ℕ) :
    total N j ≤ total n j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm]
  refine (total_append m n j).trans (sum_le_sum fun b _ => ?_)
  exact (mul_le_mul_of_nonneg_right (total_bound m (b+j))
    (bias_nonneg n b j)).trans_eq (one_mul _)

private theorem total_shift_sum (r n l j b : ℕ) (hb : b ≤ n) :
    (∑ c ∈ range (l+1), total r (c+(b+j))) ≤
      ∑ i ∈ range (n+l+j+1), total r i := by
  calc
    _ ≤ ∑ i ∈ range ((b+j)+(l+1)), total r i := by
      rw [sum_range_add (total r) (b+j) (l+1)]
      simp_rw [Nat.add_comm _ (b+j)]
      exact le_add_of_nonneg_left (sum_nonneg fun i _ => total_nonneg _ _)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
      fun i _ _ => total_nonneg _ _

private theorem total_middle (r n l j b : ℕ) (hb : b ≤ n) :
    (∑ t ∈ range (l+1), total (r+t) (b+j)) ≤
      2 * ∑ i ∈ range (n+l+j+1), total r i := by
  calc
    _ ≤ ∑ t ∈ range (l+1), ∑ c ∈ range (l+1),
          total r (c+(b+j)) * mass t c := by
      apply sum_le_sum
      intro t ht
      have ht' : t+1 ≤ l+1 := mem_range.mp ht
      refine (total_append r t (b+j)).trans ?_
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_mono ht') ?_)
      · exact sum_le_sum fun c _ =>
          mul_le_mul_of_nonneg_left (bias_le_mass _ _ _) (total_nonneg _ _)
      · exact fun c _ _ => mul_nonneg (total_nonneg _ _) (mass_nonneg _ _)
    _ ≤ (∑ c ∈ range (l+1), total r (c+(b+j))) * 2 := by
      rw [sum_comm, sum_mul]
      apply sum_le_sum
      intro c _
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (mass_spacer (l+1) c) (total_nonneg _ _)
    _ ≤ _ := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (total_shift_sum r n l j b hb) (by norm_num)

/-- A block of length r, a spacer of length at most l and a tail of
length n bound the digit discrepancy of every compatible word length. -/
theorem total_spacer (N r n l j : ℕ) (hn : r+n+l ≤ N) :
    ((l+1 : ℕ) : ℝ) * total N j ≤
      2 * (∑ i ∈ range (n+l+j+1), total r i) * total n j := by
  calc
    _ = ∑ _t ∈ range (l+1), total N j := by
      rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ ∑ t ∈ range (l+1), ∑ b ∈ range (n+1),
          total (r+t) (b+j) * bias n b j := by
      apply sum_le_sum
      intro t ht
      have ht' : t < l+1 := mem_range.mp ht
      exact (total_suffix (show r+t+n ≤ N by omega) j).trans
        (total_append (r+t) n j)
    _ ≤ _ := by
      rw [sum_comm, total.eq_1 n j, mul_sum]
      apply sum_le_sum
      intro b hb
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right
        (total_middle r n l j b (Nat.le_of_lt_succ (mem_range.mp hb)))
        (bias_nonneg n b j)

end Collatz.Digit
