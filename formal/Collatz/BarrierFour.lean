import Collatz.BarrierFourStep

/-!
# A four-copy estimate on binary residues

With weight a per odd step, the mass of any prescribed parity in four
copies is at most 0.5024 times the full mass. Each fresh binary digit
obeys the same bound after removing the preceding parity bits.
-/

namespace Collatz.Barrier

open Finset

namespace Four

noncomputable def bit (a : ℝ) (j : ℤ) (e f g h : ℕ) : ℝ :=
  if ((e:ℤ)+f+g+h)%2=j%2 then a^e*a^f*a^g*a^h else 0

noncomputable def test (a : ℝ) (u : ℕ) (A B C D j : ℤ) (x y z w : ℕ) : ℝ :=
  if (lin A B C D x y z w - j) % 2^u = 0 then
    a^oddInputs u x * a^oddInputs u y * a^oddInputs u z * a^oddInputs u w else 0

private theorem boundEven (a : ℝ) (ha : 17/10 ≤ a) (ha' : a ≤ 171/100) :
    ((1+a)^4+(a-1)^4)/2 ≤ (5024/10000:ℝ)*(1+a)^4 := by
  have h : 0 ≤ (1+a)^4 := by positivity
  have h₀ : 0 ≤ a-1 := by linarith
  have h₁ : a-1 ≤ (262/1000)*(1+a) := by linarith
  have h₂ := pow_le_pow_left₀ h₀ h₁ 4
  rw [mul_pow] at h₂
  linarith only [h, h₂]

private theorem one (a : ℝ) (ha : 17/10 ≤ a) (ha' : a ≤ 171/100) (j : ℤ) :
    sum4 2 (bit a j) ≤ (5024/10000:ℝ)*(1+a)^4 := by
  have he := boundEven a ha ha'
  rcases show j%2 = 0 ∨ j%2 = 1 by omega with h | h
  · apply le_trans _ he
    norm_num [sum4, bit, sum_range_succ, h]
    apply le_of_eq
    ring
  · have ho : ((1+a)^4-(a-1)^4)/2 ≤ ((1+a)^4+(a-1)^4)/2 := by
      linarith only [show 0 ≤ (a-1)^4 by positivity]
    apply le_trans _ (ho.trans he)
    norm_num [sum4, bit, sum_range_succ, h]
    apply le_of_eq
    ring

private theorem piece (a : ℝ) (ha : 0 ≤ a) (u : ℕ) (A B C D j : ℤ)
    (ha₁ : A%2=1) (hb : B%2=1) (hc : C%2=1) (hd : D%2=1)
    (e f g h x y z w : ℕ) (he : e < 2) (hf : f < 2) (hg : g < 2) (hh : h < 2) :
    test a (u+1) A B C D j (e+2*x) (f+2*y) (g+2*z) (h+2*w) ≤
      bit a j e f g h *
      test a u (cf A e) (cf B f) (cf C g) (cf D h) (shift A B C D j e f g h / 2)
        (child u e x) (child u f y) (child u g z) (child u h w) := by
  unfold test bit
  by_cases H : (lin A B C D (e+2*x) (f+2*y) (g+2*z) (h+2*w) - j) % 2^(u+1) = 0
  · have hr := reduce u A B C D j ha₁ hb hc hd e f g h x y z w he hf hg hh H
    rw [ite_eq_left H, ite_eq_left hr.1, ite_eq_left hr.2, charge u e x he, charge u f y hf,
      charge u g z hg, charge u h w hh]
    simp only [pow_add]
    apply le_of_eq
    ring
  · rw [ite_eq_right H]
    split_ifs <;> positivity




private theorem sum4_mono (m : ℕ) (F G : ℕ → ℕ → ℕ → ℕ → ℝ)
    (h : ∀ e f g h : ℕ, e < m → f < m → g < m → h < m → F e f g h ≤ G e f g h) :
    sum4 m F ≤ sum4 m G :=
  sum_le_sum fun e he => sum_le_sum fun f hf => sum_le_sum fun g hg =>
    sum_le_sum fun i hi => h e f g i (mem_range.mp he) (mem_range.mp hf)
      (mem_range.mp hg) (mem_range.mp hi)

private theorem mul_sum4 (m : ℕ) (a : ℝ) (F : ℕ → ℕ → ℕ → ℕ → ℝ) :
    a * sum4 m F = sum4 m (fun x y z w => a * F x y z w) := by
  simp only [sum4, mul_sum]

private theorem sum4_mul (m : ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℝ) (a : ℝ) :
    sum4 m F * a = sum4 m (fun x y z w => F x y z w * a) := by
  simp only [sum4, sum_mul]

theorem mass_le (a : ℝ) (ha : 17/10 ≤ a) (ha' : a ≤ 171/100)
    (u : ℕ) (A B C D j : ℤ) (ha₁ : A%2=1) (hb : B%2=1) (hc : C%2=1) (hd : D%2=1) :
    sum4 (2^u) (test a u A B C D j) ≤ ((5024/10000:ℝ) * (1+a)^4)^u := by
  induction u generalizing A B C D j with
  | zero => simp [sum4, test, oddInputs]
  | succ u ih =>
    have ha₀ : 0 ≤ a := by linarith
    rw [split, pow_succ']
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (one a ha ha' j) (by positivity))
    rw [sum4_mul]
    apply sum4_mono
    intro e f g h he hf hg hh
    have hp : 0 ≤ bit a j e f g h := by
      unfold bit
      split_ifs <;> positivity
    have h₁ := ih (cf A e) (cf B f) (cf C g) (cf D h) (shift A B C D j e f g h / 2)
      (cf_odd A ha₁ e) (cf_odd B hb f) (cf_odd C hc g) (cf_odd D hd h)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ hp)
    rw [← perm4 u e f g h (test a u (cf A e) (cf B f) (cf C g) (cf D h)
      (shift A B C D j e f g h / 2)), mul_sum4]
    apply sum4_mono
    intro x y z w _ _ _ _
    exact piece a ha₀ u A B C D j ha₁ hb hc hd e f g h x y z w he hf hg hh

end Four

/-- Every residue of the signed sum of four starts receives at most
a 0.5024 fraction of the full weight per binary digit. -/
theorem four_bits (a : ℝ) (ha : 17/10 ≤ a) (ha' : a ≤ 171/100) (u : ℕ) (j : ℤ) :
    (∑ x ∈ range (2^u), ∑ y ∈ range (2^u), ∑ z ∈ range (2^u), ∑ w ∈ range (2^u),
      if ((x:ℤ) - y - z + w - j) % (2^u) = 0 then
        a^oddInputs u x * a^oddInputs u y * a^oddInputs u z * a^oddInputs u w else 0) ≤
      ((5024/10000:ℝ) * (1+a)^4)^u := by
  simpa only [Four.sum4, Four.test, Four.lin, one_mul, neg_one_mul, sub_eq_add_neg] using
    (Four.mass_le a ha ha' u 1 (-1) (-1) 1 j rfl (by decide) (by decide) rfl)

end Collatz.Barrier
