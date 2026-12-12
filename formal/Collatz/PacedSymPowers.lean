import Collatz.PacedSymMass
import Collatz.BranchApplication
import Collatz.BarrierPlanPowers

/-!
# Power summability of both mass distributions

A small exceptional mass outside a short list controls every truncated
sum of weights. Integrate the truncations over dyadic scales.
-/

namespace Collatz.Barrier.Strong.Sym

open Finset Filter Collatz.Mean Collatz.Branch
open scoped Classical

private theorem cost_power {p : ℝ} (hp : 18969 / 20000 ≤ p) :
    (964899/1000000:ℝ) * (2:ℝ)^(1-p) < 1 :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (show 1-p ≤ 1031/20000 by linarith)) (by norm_num)) paced_gain

theorem terminal_power_sum_of_order (h : UniformRate) {p : ℝ}
    (hp : 18969/20000 ≤ p) (hl : p < 1) {a : ℕ → ℝ}
    (hd : ∀ j, HasDensity (Member j) (a j)) :
    Summable (fun j => (a j)^(p:ℝ)) := by
  have h₁ : 0 < 1-p := by linarith
  have h₂ : 1-p < 1 := by linarith
  have hh := Plan.terminal_power_sum relay relay_suitable (relay_rate h)
    (by norm_num [relay, Plan.Paced.Cadence.relay] : relay.localBase < 964899/1000000)
    h₁ h₂ (cost_power hp) hd
  rwa [show (1-(1-p)) = p by ring] at hh

theorem terminal_power_sum (h : UniformRate) {a : ℕ → ℝ}
    (hd : ∀ j, HasDensity (Member j) (a j)) :
    Summable (fun j => (a j)^(18969/20000:ℝ)) :=
  terminal_power_sum_of_order h (by norm_num) (by norm_num) hd

theorem component_power_sum_of_order (h : UniformRate) {p : ℝ}
    (hp : 18969/20000 ≤ p) (hl : p < 1) {a : ℕ → ℝ}
    (hd : ∀ m, HasDensity (Component m) (a m)) :
    Summable (fun m => (a m)^(p:ℝ)) := by
  have h₁ : 0 < 1-p := by linarith
  have h₂ : 1-p < 1 := by linarith
  have hh := Plan.component_power_sum relay relay_suitable (relay_rate h)
    (by norm_num [relay, Plan.Paced.Cadence.relay] : relay.localBase < 964899/1000000)
    h₁ h₂ (cost_power hp) hd
  rwa [show (1-(1-p)) = p by ring] at hh

theorem component_power_sum (h : UniformRate) {a : ℕ → ℝ}
    (hd : ∀ m, HasDensity (Component m) (a m)) :
    Summable (fun m => (a m)^(18969/20000:ℝ)) :=
  component_power_sum_of_order h (by norm_num) (by norm_num) hd

/-- Both countable mass distributions have finite sums of powers below one.
The sum of the component masses is one and that of the terminal masses is
the mass of the component containing one. -/
theorem mass_powers (h : UniformRate) :
    ∃ a b : ℕ → ℝ, (∀ j, HasDensity (Member j) (a j)) ∧
      (∀ m, HasDensity (Component m) (b m)) ∧ HasSum a (b 1) ∧ HasSum b 1 ∧
      ∀ p : ℝ, 18969/20000 ≤ p → p < 1 →
        Summable (fun j => (a j)^p) ∧ Summable (fun m => (b m)^p) := by
  obtain ⟨a,ha⟩ := exists_masses
  obtain ⟨b,hb,hd,hc,_⟩ := component_law
  have ht := fun j => (ha j).1
  exact ⟨a,b,ht,hc,branch_sum ht hd,hb,fun _ hp hl =>
    ⟨terminal_power_sum_of_order h hp hl ht, component_power_sum_of_order h hp hl hc⟩⟩

end Collatz.Barrier.Strong.Sym
