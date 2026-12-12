import Collatz.FactorTight

/-!
# Charged translation estimates from a six-trit certificate

Both tests use the same factorization, with two different fixed slack
budgets. The term from the ternary calculation now uses 1.01865.
-/

namespace Collatz.Barrier.Strong.Factor.Six

open Finset Plan.Paced
open scoped Classical

private theorem lift_rate {W : ℕ → ℕ} {v : ℝ} {u : Mode} (hb : Y.PricedAt W 5030 27 v)
    (hw : u.width = 5030) (hg : u.slack = 27) (ht : u.toll = Trit.charge) (hf : u.fixed = W) :
    Flexible u v := by
  obtain ⟨K,hK,h⟩ := hb
  refine ⟨K,hK,?_⟩
  intro k m G lo hk hk' hg'
  rw [hw] at hk hk'
  rw [hg] at hg'
  rw [ht,hf]
  apply le_trans _ (h k m G lo hk hk' hg')
  apply Nat.cast_le.mpr
  apply card_le_card
  intro n hn
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨h₁,h₂⟩

set_option exponentiation.threshold 512 in
private theorem gain_of {v d : ℝ} {r a : ℕ} (_hv : 0 ≤ v) (_hd : 0 ≤ d)
    (h₁ : v^200 * 2^10 ≤ d)
    (h₂ : d^500 * 2^r < 1) (ha : a = 5000 + r) :
    v * (2:ℝ)^((a:ℝ)/100000) < 1 := by
  apply lt_of_pow_lt_pow_left₀ 100000 (by norm_num)
  rw [mul_pow,one_pow,← Real.rpow_natCast ((2:ℝ)^((a:ℝ)/100000)),
    ← Real.rpow_mul (by norm_num)]
  rw [show ((a:ℝ)/100000) * (100000:ℕ) = a by push_cast;ring, Real.rpow_natCast]
  calc
    _ = (v^200 * 2^10)^500 * 2^r := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_assoc, ← pow_add,ha]
    _ ≤ d^500 * 2^r :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₁ _) (by norm_num)
    _ < _ := h₂

namespace Fast

private theorem affordable (m : ℕ) : Trit.Affordable (19*m/10) m 49 := by
  unfold Trit.Affordable
  apply le_of_pow_le_pow_left₀ (by decide : 10 ≠ (0:ℕ)) (by positivity)
  rw [← pow_mul, pow_right_comm (49:ℝ)]
  calc
    _ ≤ ((1403/1000:ℝ)^4*2)^(19*m) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    _ ≤ _ := by rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

private theorem hold : (28977/1000000000:ℝ) ≤ (99792524/100000000:ℝ)^5031 := by
  have h : (922193971/1000000000:ℝ) ≤ (99792524/100000000:ℝ)^39 := by norm_num
  rw [show (5031:ℕ) = 39*129 by decide, pow_mul]
  exact (by norm_num : (28977/1000000000:ℝ) ≤ (922193971/1000000000:ℝ)^129).trans
    (pow_le_pow_left₀ (by norm_num) h _)

theorem priced : Y.PricedAt (fun m => 19*m/10) 5030 27 (9639028/10000000) :=
  Y.uniform_at (R := 9639027/10000000) (M := 10000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro m; omega) affordable (by norm_num) (by norm_num) (by norm_num)
    hold (by norm_num) (by norm_num) (by norm_num) (by linarith only [Trit.z_le])
    (by norm_num) (by norm_num) separate

theorem flexible : Flexible .factor (9639028/10000000) :=
  lift_rate priced rfl rfl rfl rfl

set_option exponentiation.threshold 512 in
theorem paced_gain : (963903/1000000:ℝ) * (2:ℝ)^(5304/100000:ℝ) < 1 := by
  simpa only [Nat.cast_ofNat] using
    (gain_of (a := 5304) (r := 304) (d := 656095/1000000) (v := 963903/1000000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide))

end Fast

namespace Tight

private theorem affordable (m : ℕ) : Trit.Affordable (m/18) m (1121/1000) := by
  unfold Trit.Affordable
  apply le_of_pow_le_pow_left₀ (by decide : 18 ≠ (0:ℕ)) (by positivity)
  rw [← pow_mul, pow_right_comm (1121/1000:ℝ)]
  calc
    _ ≤ ((1403/1000:ℝ)^4*2)^m :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by norm_num) _

private theorem hold : (112695/10000000000:ℝ) ≤ (99773793/100000000:ℝ)^5031 := by
  have h : (915467274/1000000000:ℝ) ≤ (99773793/100000000:ℝ)^39 := by norm_num
  rw [show (5031:ℕ) = 39*129 by decide, pow_mul]
  exact (by norm_num : (112695/10000000000:ℝ) ≤ (915467274/1000000000:ℝ)^129).trans
    (pow_le_pow_left₀ (by norm_num) h _)

theorem priced : Y.PricedAt (fun m => m/18) 5030 27 (9637219/10000000) :=
  Y.uniform_at (R := 9637218/10000000) (M := 10000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro m; omega) affordable (by norm_num) (by norm_num) (by norm_num)
    hold (by norm_num) (by norm_num) (by norm_num) (by linarith only [Trit.z_le])
    (by norm_num) (by norm_num) separate

theorem flexible : Flexible .tight (9637219/10000000) :=
  lift_rate priced rfl rfl rfl rfl

set_option exponentiation.threshold 512 in
theorem paced_gain : (963722/1000000:ℝ) * (2:ℝ)^(5331/100000:ℝ) < 1 := by
  simpa only [Nat.cast_ofNat] using
    (gain_of (a := 5331) (r := 331) (d := 631910/1000000) (v := 963722/1000000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide))

end Tight

end Collatz.Barrier.Strong.Factor.Six
