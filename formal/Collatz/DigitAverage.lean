import Collatz.DigitBias
import Collatz.DigitTypical

/-!
# Averaging the worst discrepancy over digit positions

Each count and position may use its own test. Negating the test
absorbs the absolute value. Finite summation then allows one common
positive tolerance for all the approximations to the suprema.
-/

namespace Collatz.Digit

open Finset

private theorem signed_slice (n p j : ℕ) (φ : Test (p+j)) :
    ∃ ψ : Test (p+j), |slice n p φ.f| = slice n p ψ.f := by
  by_cases h : 0 ≤ slice n p φ.f
  · exact ⟨φ, abs_of_nonneg h⟩
  let ψ : Test (p+j) := ⟨fun z => -φ.f z,
    fun z => by rw [abs_neg]; exact φ.bound z,
    fun z => by rw [φ.period],
    fun z => by linarith only [φ.center z]⟩
  refine ⟨ψ, ?_⟩
  rw [abs_of_neg (lt_of_not_ge h)]
  unfold slice
  rw [← sum_filter, ← sum_filter]
  simp only [ψ, sum_neg_distrib, neg_div]

private theorem near_bias (n p j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : Test (p+j), bias n p j ≤ slice n p φ.f + ε := by
  by_contra! h
  have hu : bias n p j ≤ bias n p j - ε := by
    apply bias_le
    intro φ
    obtain ⟨ψ, hψ⟩ := signed_slice n p j φ
    rw [hψ]
    linarith only [h ψ]
  linarith only [hu, hε]

/-- A uniform bound for signed test families also bounds the sum of
the individual suprema, even when the set of positions is empty. -/
theorem total_sum_le_of_slice (n k : ℕ) {C : ℝ}
    (hs : ∀ φ : ∀ p j : ℕ, Test (p+j),
      (∑ p ∈ range (n+1), ∑ j ∈ range k, slice n p (φ p j).f) ≤ C) :
    (∑ j ∈ range k, total n j) ≤ C := by
  by_contra! h
  let m := ((n+1:ℕ) : ℝ) * k
  let ε := ((∑ j ∈ range k, total n j) - C) / (m + 1)
  have hm : 0 < m + 1 := by unfold m; positivity
  have hε : 0 < ε := div_pos (sub_pos.mpr h) hm
  let φ : ∀ p j : ℕ, Test (p+j) := fun p j => Classical.choose (near_bias n p j hε)
  have hu : (∑ j ∈ range k, total n j) ≤ C + m * ε := by
    unfold total
    rw [sum_comm]
    calc
      _ ≤ ∑ p ∈ range (n+1), ∑ j ∈ range k, (slice n p (φ p j).f + ε) :=
        sum_le_sum fun p _ => sum_le_sum fun j _ => Classical.choose_spec (near_bias n p j hε)
      _ = (∑ p ∈ range (n+1), ∑ j ∈ range k, slice n p (φ p j).f) + m * ε := by
        simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, m, mul_assoc]
      _ ≤ C + m * ε := by exact add_le_add_left (hs φ) _
  have he : ε * (m+1) = (∑ j ∈ range k, total n j) - C := div_mul_cancel₀ _ hm.ne'
  linarith only [he, hu, hε]

/-- Sum of the worst discrepancies over the first k offsets. -/
theorem total_sum_le (n k L : ℕ) (hk : 10*k ≤ n) (hL : 3 ≤ L) (hn : L^10 ≤ n) :
    (∑ j ∈ range k, total n j) ≤ 25 * (n : ℝ) / L :=
  total_sum_le_of_slice n k (sum_slice_le n k L hk hL hn)

end Collatz.Digit
