import Collatz.PassageBase

/-!
# Balancing the starting scale and a polynomial error

Take the starting rank V of order c^R. The cost of the initial
descent estimate is linear in V. Taking the exponent a large enough
that c^a ≥ 2 makes the additional error at most D / 2^R.
-/

namespace Collatz.Passage

private theorem rank_bound {c : ℝ} (hc : 1 < c) (R V₀ : ℕ) :
    ((V₀ + R + ⌈c^R⌉₊ : ℕ) : ℝ) ≤ (V₀ + 2 + 1/(c-1) : ℝ) * c^R := by
  have h₁ : 1 ≤ c^R := one_le_pow₀ hc.le
  have h₂ : (R:ℝ) ≤ 1 / (c-1) * c^R := by
    have hpow := one_add_mul_le_pow (show -2 ≤ c - 1 by linarith) R
    rw [show 1 + (c-1) = c by ring] at hpow
    rw [div_mul_eq_mul_div, one_mul]
    exact (le_div_iff₀ (sub_pos.mpr hc)).mpr (by linarith)
  have h₃ := Nat.ceil_lt_add_one (show 0 ≤ c^R by linarith)
  have h₄ := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) V₀)
  push_cast
  linarith only [h₁, h₂, h₃, h₄]

private theorem tail_bound {c D : ℝ} {a R V : ℕ} (hc : 1 < c) (ha : 2 ≤ c^a)
    (hD : 0 ≤ D) (hV : c^R ≤ (V:ℝ)) (A : Finset ℕ) :
    D / (V:ℝ)^a ≤ D * (R+33:ℝ) * c^R * ((9659067/10000000:ℝ)^R + A.card / (2:ℝ)^R) := by
  have hc' : 0 < c := by linarith
  have hp : (2:ℝ)^R ≤ (V:ℝ)^a := by
    apply (pow_le_pow_left₀ (by norm_num) ha R).trans
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by positivity) hV a
  calc
    _ ≤ D / (2:ℝ)^R := div_le_div_of_nonneg_left hD (by positivity) hp
    _ = D * 1 * 1 * ((1/2:ℝ)^R + 0) := by rw [div_pow, one_pow]; ring
    _ ≤ _ := by
      have hr : 1 ≤ (R+33:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) R]
      have h₁ : 1 ≤ c^R := one_le_pow₀ hc.le
      gcongr D * ?_ * ?_ * (?_^R + ?_)
      · norm_num
      · positivity

/-- For any prescribed exponential slack c > 1, choose the error
exponent before the constants D and V₀. The final constant K is
uniform in both the landing rank and the forbidden set. -/
theorem balance (c : ℝ) (hc : 1 < c) :
    ∃ a : ℕ, 0 < a ∧ ∀ D : ℝ, 0 ≤ D → ∀ V₀ : ℕ, ∃ K : ℝ, 0 < K ∧
      ∀ R : ℕ, ∀ A : Finset ℕ, ∃ V : ℕ, V₀ ≤ V ∧ R ≤ V ∧
        base (2*V) R A + D / (V:ℝ)^a ≤
          K * (R+33:ℝ) * c^R * ((9659067/10000000:ℝ)^R + A.card / (2:ℝ)^R) := by
  obtain ⟨a, ha⟩ := pow_unbounded_of_one_lt 2 hc
  have hap : 0 < a := by
    by_contra! h
    have hz := Nat.eq_zero_of_le_zero h
    norm_num [hz] at ha
  refine ⟨a, hap, ?_⟩
  intro D hD V₀
  let B : ℝ := V₀ + 2 + 1/(c-1)
  have hd := sub_pos.mpr hc
  have hb : 0 < B := by unfold B; positivity
  refine ⟨17920000 * (256 * B + 1) + D, by positivity, ?_⟩
  intro R A
  let V := V₀ + R + ⌈c^R⌉₊
  refine ⟨V, by unfold V; omega, by unfold V; omega, ?_⟩
  have hlow : c^R ≤ (V:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (by unfold V; omega))
  have hu : (V:ℝ) ≤ B * c^R := rank_bound hc R V₀
  have hl : 1 ≤ c^R := one_le_pow₀ hc.le
  have he : 128 * ((2*V : ℕ) : ℝ) + 1 ≤ (256 * B + 1) * c^R := by
    push_cast
    linarith only [hu, hl]
  rw [add_mul, add_mul, add_mul]
  apply add_le_add _ (tail_bound hc ha.le hD hlow A)
  unfold base
  rw [mul_right_comm _ (R+33:ℝ) (c^R), mul_assoc (17920000:ℝ) (256 * B + 1) (c^R)]
  gcongr 17920000 * ?_ * _ * _

end Collatz.Passage
