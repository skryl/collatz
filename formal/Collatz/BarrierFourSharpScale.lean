import Collatz.BarrierFourSharpRows

namespace Collatz.Barrier.Four.Sharp

open Finset

noncomputable def weight (a : ℝ) (A B C D j : ℤ) (e f g h : ℕ) : ℝ :=
  bit a j e f g h *
    (value (cf A e) (cf B f) (cf C g) (cf D h) (shift A B C D j e f g h/2) : ℝ)

private theorem bit_scale (a : ℝ) (ha : a = 1709000051/1000000000) (A B C D j : ℤ)
    (e f g h : ℕ) (he : e < 2) (hf : f < 2) (hg : g < 2) (hh : h < 2) :
    (bot:ℝ)^4 * weight a A B C D j e f g h = (chargeBit A B C D j e f g h:ℝ) := by
  have hab : (bot:ℝ)*a = (top:ℝ) := by norm_num [top, bot, ha]
  have hs : e+f+g+h+(4-(e+f+g+h)) = 4 := by omega
  unfold weight bit chargeBit
  by_cases H : ((e:ℤ)+f+g+h)%2=j%2
  · rw [ite_eq_left H, ite_eq_left H, ←pow_add, ←pow_add, ←pow_add,
      ←mul_assoc, ←hs, pow_add, mul_right_comm _ _ (a^(e+f+g+h)), ←mul_pow, hab]
    push_cast
    rw [hs]
  · simp only [ite_eq_right H, zero_mul, mul_zero, Nat.cast_zero]

private theorem row_scale (a : ℝ) (ha : a = 1709000051/1000000000) (A B C D j : ℤ) :
    (bot:ℝ)^4 * sum4 2 (weight a A B C D j) = (chargeRow A B C D j:ℝ) := by
  have hc : sum4 2 (fun e f g h => (chargeBit A B C D j e f g h:ℝ)) =
      (chargeRow A B C D j:ℝ) := by
    simp only [sum4, sum_range_succ, sum_range_zero, zero_add, chargeRow, atZeroOne, Nat.cast_add]
  rw [←hc, mul_sum4]
  refine sum_congr rfl fun e he => sum_congr rfl fun f hf =>
    sum_congr rfl fun g hg => sum_congr rfl fun h hh => ?_
  exact bit_scale a ha A B C D j e f g h (mem_range.mp he) (mem_range.mp hf)
    (mem_range.mp hg) (mem_range.mp hh)

theorem step (a : ℝ) (ha : a = 1709000051/1000000000) (A B C D j : ℤ)
    (hA : A%2=1) (hB : B%2=1) (hC : C%2=1) (hD : D%2=1) :
    sum4 2 (weight a A B C D j) ≤
      (5005/10000:ℝ)*(1+a)^4*value A B C D j := by
  have h := (row_bound A B C D j hA hB hC hD).2
  have hr : (10000:ℝ)*chargeRow A B C D j ≤
      (5005:ℝ)*((top:ℝ)+bot)^4*value A B C D j := by exact_mod_cast h
  have hab : (bot:ℝ)*(1+a) = (top:ℝ)+bot := by norm_num [top, bot, ha]
  have hb : (0:ℝ) < bot := by norm_num [bot]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 10000*(bot:ℝ)^4 by positivity)
  rw [mul_assoc, row_scale a ha]
  refine hr.trans_eq ?_
  rw [←hab, mul_pow]
  ring

end Collatz.Barrier.Four.Sharp
