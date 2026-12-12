import Collatz.StrongTransferLabels
import Collatz.BarrierPlanPowers

/-!
# Power summability of both mass distributions

A small exceptional mass outside a short list controls every truncated
sum of weights. Integrate the truncations over dyadic scales.
-/

namespace Collatz.Barrier.Strong

open Finset Filter Collatz.Mean Collatz.Branch
open scoped Classical

theorem local_gain : (96572511/100000000:ℝ) * (2:ℝ)^(100631/2000000:ℝ) < 1 := by
  let v : ℝ := 96572511/100000000
  have hp : 0 < v := by unfold v; norm_num
  have h₁ : v^20 * 2 ≤ 995635723/1000000000 := by unfold v; norm_num
  have h₂ : (995635723/1000000000:ℝ)^125 ≤ 57884038/100000000 := by norm_num
  have h₃ : (57884038/100000000:ℝ)^40 * 2^31 ≤ 68279/100000 := by norm_num
  have h₄ : (68279/100000:ℝ)^20 * 2^11 < 1 := by norm_num
  have h₅ : v^100000 * 2^5031 ≤ 68279/100000 := by
    calc
      _ = ((v^20 * 2)^125)^40 * 2^31 := by
        rw [← pow_mul, mul_pow, ← pow_mul, mul_assoc, ← pow_add]
      _ ≤ (57884038/100000000:ℝ)^40 * 2^31 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
          ((pow_le_pow_left₀ (by positivity) h₁ _).trans h₂) _) (by norm_num)
      _ ≤ _ := h₃
  apply lt_of_pow_lt_pow_left₀ 2000000 (by norm_num)
  rw [mul_pow,one_pow,← Real.rpow_natCast ((2:ℝ)^(100631/2000000:ℝ)),
    ← Real.rpow_mul (by norm_num)]
  rw [show (100631/2000000:ℝ) * (2000000:ℕ) = (100631:ℕ) by norm_num, Real.rpow_natCast]
  calc
    _ = (v^100000 * 2^5031)^20 * 2^11 := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_assoc, ← pow_add]
    _ ≤ (68279/100000:ℝ)^20 * 2^11 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₅ _) (by norm_num)
    _ < _ := h₄

private theorem cost_power {p : ℝ} (hp : 9496845 / 10000000 ≤ p) :
    (96572511/100000000:ℝ) * (2:ℝ)^(1-p) < 1 :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (show 1-p ≤ 100631/2000000 by linarith)) (by norm_num)) local_gain

theorem terminal_power_sum_of_order (h : Rate) {p : ℝ}
    (hp : 9496845/10000000 ≤ p) (hl : p < 1) {a : ℕ → ℝ}
    (hd : ∀ j, HasDensity (Member j) (a j)) :
    Summable (fun j => (a j)^(p:ℝ)) := by
  have h₁ : 0 < 1-p := by linarith
  have h₂ : 1-p < 1 := by linarith
  have hh := Plan.terminal_power_sum schedule suitable h
    (by norm_num [schedule] : schedule.localBase < 96572511/100000000)
    h₁ h₂ (cost_power hp) hd
  rwa [show (1-(1-p)) = p by ring] at hh

theorem terminal_power_sum (h : Rate) {a : ℕ → ℝ}
    (hd : ∀ j, HasDensity (Member j) (a j)) :
    Summable (fun j => (a j)^(9496854/10000000:ℝ)) :=
  terminal_power_sum_of_order h (by norm_num) (by norm_num) hd

theorem component_power_sum_of_order (h : Rate) {p : ℝ}
    (hp : 9496845/10000000 ≤ p) (hl : p < 1) {a : ℕ → ℝ}
    (hd : ∀ m, HasDensity (Component m) (a m)) :
    Summable (fun m => (a m)^(p:ℝ)) := by
  have h₁ : 0 < 1-p := by linarith
  have h₂ : 1-p < 1 := by linarith
  have hh := Plan.component_power_sum schedule suitable h
    (by norm_num [schedule] : schedule.localBase < 96572511/100000000)
    h₁ h₂ (cost_power hp) hd
  rwa [show (1-(1-p)) = p by ring] at hh

theorem component_power_sum (h : Rate) {a : ℕ → ℝ}
    (hd : ∀ m, HasDensity (Component m) (a m)) :
    Summable (fun m => (a m)^(9496854/10000000:ℝ)) :=
  component_power_sum_of_order h (by norm_num) (by norm_num) hd

end Collatz.Barrier.Strong
