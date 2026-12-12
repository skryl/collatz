import Collatz.DigitWord
import Collatz.DigitMoment
import Collatz.DigitMass

/-!
# Testing several ternary digits on words of bounded numerator

Injectivity at each count lets us charge the squared test to an
unrestricted sum over integers. The inequality 2ab ≤ a² + b²
balances this cost against the total mass of the retained words.
-/

namespace Collatz.Digit

open Finset

private theorem truncated_at_count (n p k L : ℕ)
    (hp : 3^(p+k) ≤ 2^n) (hL : 3 ≤ L) (φ : ∀ j, Test (p+j)) :
    2 * (n : ℝ) * L *
      |∑ j ∈ range k, slice n p (fun z => if z ≤ L^2 * 2^n then (φ j).f z else 0)| ≤
    (n : ℝ)^2 * mass n p + 3 * (L : ℝ)^4 * k := by
  let M := L^2 * 2^n
  let W := (range (2^n)).filter fun w => ones n w = p
  let S := W.filter fun w => num n w ≤ M
  let F := fun z => ∑ j ∈ range k, (φ j).f z
  have hs : (∑ j ∈ range k, slice n p (fun z => if z ≤ M then (φ j).f z else 0)) =
      (∑ w ∈ S, F (num n w)) / 2^n := by
    unfold slice
    rw [← sum_div, sum_comm]
    congr 1
    unfold S W F
    rw [sum_filter, sum_filter]
    refine sum_congr rfl (fun w _ => ?_)
    by_cases h : ones n w = p <;> by_cases u : num n w ≤ M <;> simp [h,u]
  have hi : Set.InjOn (num n) S := by
    intro x hx y hy he
    obtain ⟨hx', hpx⟩ := mem_filter.mp (mem_filter.mp hx).1
    obtain ⟨hy', hpy⟩ := mem_filter.mp (mem_filter.mp hy).1
    exact num_inj (mem_range.mp hx') (mem_range.mp hy') (hpx.trans hpy.symm) he
  have ht : S.image (num n) ⊆ range (M+1) := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hw).2)
  have h₂ : (∑ w ∈ S, F (num n w)^2) ≤ 3 * (L : ℝ)^2 * 2^n * k := by
    rw [← sum_image (f := fun z => F z ^ 2) hi]
    refine (sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => sq_nonneg _)).trans ?_
    refine (test_second_moment p k (M+1) φ).trans ?_
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg k)
    have h₁ : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
    have h₂ : (1 : ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
    have h₃ : (3 : ℝ)^(p+k) ≤ 2^n := by exact_mod_cast hp
    have h₄ := mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 2) h₁) (show (0 : ℝ) ≤ 2^n by positivity)
    simp only [M, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]
    linarith
  have hw : (S.card : ℝ) ≤ W.card := Nat.cast_le.mpr (card_filter_le _ _)
  have hpos : (0 : ℝ) < 2^n := by positivity
  rw [hs, abs_div, abs_of_pos hpos, ← mul_div_assoc, div_le_iff₀ hpos]
  calc
    _ ≤ 2 * (n : ℝ) * L * ∑ w ∈ S, |F (num n w)| :=
      mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ ∑ w ∈ S, ((n : ℝ)^2 + (L : ℝ)^2 * F (num n w)^2) := by
      rw [mul_sum]
      refine sum_le_sum (fun w _ => ?_)
      have h := sq_nonneg ((n : ℝ) - L * |F (num n w)|)
      rw [sub_sq, mul_pow, sq_abs] at h
      linarith
    _ = (S.card : ℝ) * n^2 + (L : ℝ)^2 * ∑ w ∈ S, F (num n w)^2 := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
    _ ≤ (W.card : ℝ) * n^2 + (L : ℝ)^2 * (3 * L^2 * 2^n * k) :=
      add_le_add (mul_le_mul_of_nonneg_right hw (by positivity))
        (mul_le_mul_of_nonneg_left h₂ (by positivity))
    _ = _ := by
      change _ = ((n : ℝ)^2 * ((W.card : ℝ) / 2^n) + 3 * (L : ℝ)^4 * k) * 2^n
      rw [add_mul, mul_assoc ((n : ℝ)^2), div_mul_cancel₀ _ hpos.ne']
      ring

/-- Sum the digit tests on the retained words, taking absolute values
after summing the tests at each count. -/
theorem sum_abs_truncated_le (n k L : ℕ) (T : Finset ℕ)
    (hT : ∀ p ∈ T, p ≤ n ∧ 3^(p+k) ≤ 2^n)
    (hc : T.card * L^4 ≤ 2*n) (hk : k ≤ n) (hL : 3 ≤ L)
    (φ : ∀ p j : ℕ, Test (p+j)) :
    (∑ p ∈ T, |∑ j ∈ range k,
      slice n p (fun z => if z ≤ L^2 * 2^n then (φ p j).f z else 0)|) ≤
    4 * (n : ℝ) / L := by
  by_cases hn : n = 0
  · have h : k = 0 := by omega
    simp [hn, h]
  have hpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hl : 0 < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht : T ⊆ range (n+1) :=
    fun p hp => mem_range.mpr (Nat.lt_succ_of_le (hT p hp).1)
  have hm : (∑ p ∈ T, mass n p) ≤ 1 := by
    rw [← mass_sum n]
    exact sum_le_sum_of_subset_of_nonneg ht fun p _ _ => mass_nonneg n p
  have ha := mul_le_mul_of_nonneg_left hm (sq_nonneg (n : ℝ))
  have hb : (T.card : ℝ) * L^4 * k ≤ 2 * n * (n : ℝ) := by
    exact_mod_cast Nat.mul_le_mul hc hk
  apply (mul_le_mul_iff_right₀ (show 0 < 2 * (n : ℝ) * L by positivity)).mp
  rw [mul_sum]
  refine (sum_le_sum fun p hp => truncated_at_count n p k L (hT p hp).2 hL (φ p)).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul,
    mul_assoc (2 * (n : ℝ)), mul_div_cancel₀ _ hl.ne']
  linarith only [ha, hb, sq_nonneg (n : ℝ)]

/-- The signed estimate on all retained words. -/
theorem sum_truncated_le (n k L : ℕ) (T : Finset ℕ)
    (hT : ∀ p ∈ T, p ≤ n ∧ 3^(p+k) ≤ 2^n)
    (hc : T.card * L^4 ≤ 2*n) (hk : k ≤ n) (hL : 3 ≤ L)
    (φ : ∀ p j : ℕ, Test (p+j)) :
    (∑ p ∈ T, ∑ j ∈ range k,
      slice n p (fun z => if z ≤ L^2 * 2^n then (φ p j).f z else 0)) ≤
    4 * (n : ℝ) / L := by
  refine le_trans ?_ (sum_abs_truncated_le n k L T hT hc hk hL φ)
  exact sum_le_sum fun _ _ => le_abs_self _

end Collatz.Digit
