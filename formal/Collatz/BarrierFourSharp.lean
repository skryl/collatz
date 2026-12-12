import Collatz.BarrierFourSharpScale

/-!
# A refined four-copy estimate using a bounded state weight
-/

namespace Collatz.Barrier

open Finset

namespace Four.Sharp

private theorem scaled (a : ℝ) (ha : a = 1709000051/1000000000)
    (u : ℕ) (A B C D j : ℤ) (ha₁ : A%2=1) (hb : B%2=1) (hc : C%2=1) (hd : D%2=1) :
    sum4 (2^u) (test a u A B C D j) ≤
      value A B C D j * (((5005/10000:ℝ) * (1+a)^4)^u / 50000) := by
  induction u generalizing A B C D j with
  | zero =>
    simp only [sum4, pow_zero,
      test, Int.emod_one, ite_true, oddInputs, one_mul]
    have h : (50000:ℝ) ≤ value A B C D j := by
      exact_mod_cast (row_bound A B C D j ha₁ hb hc hd).1
    linarith
  | succ u ih =>
    have ha₀ : 0 ≤ a := by rw [ha]; positivity
    rw [split, pow_succ']
    let q := ((5005/10000:ℝ) * (1+a)^4)^u / 50000
    have hq : 0 ≤ q := by unfold q; positivity
    have hstep := mul_le_mul_of_nonneg_right (step a ha A B C D j ha₁ hb hc hd) hq
    refine le_trans ?_ (hstep.trans_eq ?_)
    · rw [sum4_mul]
      apply sum4_mono
      intro e f g h he hf hg hh
      have hp : 0 ≤ bit a j e f g h := by
        unfold bit
        split_ifs <;> positivity
      have h₁ := ih (cf A e) (cf B f) (cf C g) (cf D h) (shift A B C D j e f g h / 2)
        (cf_odd A ha₁ e) (cf_odd B hb f) (cf_odd C hc g) (cf_odd D hd h)
      rw [weight, mul_assoc]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ hp)
      rw [← perm4 u e f g h (test a u (cf A e) (cf B f) (cf C g) (cf D h)
        (shift A B C D j e f g h / 2)), mul_sum4]
      apply sum4_mono
      intro x y z w _ _ _ _
      exact piece a ha₀ u A B C D j ha₁ hb hc hd e f g h x y z w he hf hg hh
    · unfold q
      ring

theorem mass_le (a : ℝ) (ha : a = 1709000051/1000000000)
    (u : ℕ) (A B C D j : ℤ) (ha₁ : A%2=1) (hb : B%2=1) (hc : C%2=1) (hd : D%2=1) :
    sum4 (2^u) (test a u A B C D j) ≤
      2 * ((5005/10000:ℝ) * (1+a)^4)^u := by
  have ha₀ : 0 ≤ a := by rw [ha]; positivity
  have hv : (value A B C D j:ℝ) ≤ 100000 := by exact_mod_cast value_upper A B C D j
  refine (scaled a ha u A B C D j ha₁ hb hc hd).trans
    ((mul_le_mul_of_nonneg_right hv (by positivity)).trans_eq ?_)
  ring

end Four.Sharp

/-- The signed four-copy probability is at most twice 0.5005 to the
number of digits for the barrier tilt. -/
theorem four_bits_sharp (a : ℝ) (ha : a = 1709000051/1000000000) (u : ℕ) (j : ℤ) :
    (∑ x ∈ range (2^u), ∑ y ∈ range (2^u), ∑ z ∈ range (2^u), ∑ w ∈ range (2^u),
      if ((x:ℤ) - y - z + w - j) % (2^u) = 0 then
        a^oddInputs u x * a^oddInputs u y * a^oddInputs u z * a^oddInputs u w else 0) ≤
      2 * ((5005/10000:ℝ) * (1+a)^4)^u := by
  simpa only [Four.sum4, Four.test, Four.lin, one_mul, neg_one_mul, sub_eq_add_neg] using
    (Four.Sharp.mass_le a ha u 1 (-1) (-1) 1 j rfl (by decide) (by decide) rfl)

end Collatz.Barrier
