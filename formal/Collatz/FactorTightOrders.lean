import Collatz.FactorTightCompression

/-!
# Every admissible order for the two mass distributions

The strict price comparison allows any order p between
log₂(1.928814) and one. The fixed decimal corollaries use the
separate rational comparison at order 0.94772.
-/

namespace Collatz.Barrier.Strong.Factor.Tight

open Finset Filter Topology Collatz.Mean Collatz.Branch
open scoped Classical

/-- Simultaneous summability on both distributions, with no
rounding of the threshold on the order. -/
theorem power_sums {p : ℝ} (hp : 0 < p) (hl : p < 1)
    (hg : (1928814/1000000:ℝ) < (2:ℝ)^p)
    {a b : ℕ → ℝ} (ha : ∀ j, HasDensity (Member j) (a j))
    (hb : ∀ j, HasDensity (Component j) (b j)) :
    Summable (fun j => (a j)^p) ∧ Summable (fun j => (b j)^p) := by
  have h₀ : (964407/1000000:ℝ) < (2:ℝ)^p / 2 := by linarith only [hg]
  obtain ⟨r,hr,hr'⟩ := exists_between h₀
  have h₁ : r * (2:ℝ)^(1-p) < 1 := by
    rw [Real.rpow_sub (by norm_num), Real.rpow_one, ← mul_div_assoc]
    exact (div_lt_iff₀ (by positivity)).mpr (by linarith only [hr'])
  have h₂ : mainCadence.c.price (964407/1000000) < r := by
    simpa only [show mainCadence.c.price (964407/1000000) = 964407/1000000 by
      norm_num [Plan.Paced.Budget.price,mainCadence,mainBudget]] using hr
  obtain ⟨x,y,hx,hy,_,_,h⟩ :=
    mainCadence.tuned_mass flexible (by norm_num) (by decide) h₂ hp h₁
  rw [show a = x from funext fun j => tendsto_nhds_unique (ha j) (hx j),
      show b = y from funext fun j => tendsto_nhds_unique (hb j) (hy j)]
  exact h p le_rfl hl

theorem terminal_power_sum_of_order {p : ℝ}
    (hp : 94772/100000 ≤ p) (hl : p < 1) {a : ℕ → ℝ}
    (hd : ∀ j, HasDensity (Member j) (a j)) :
    Summable (fun j => (a j)^p) := by
  obtain ⟨x,_,hx,_,_,_,h⟩ := powers
  rw [show a = x from funext fun j => tendsto_nhds_unique (hd j) (hx j)]
  exact (h p hp hl).1

theorem component_power_sum_of_order {p : ℝ}
    (hp : 94772/100000 ≤ p) (hl : p < 1) {a : ℕ → ℝ}
    (hd : ∀ m, HasDensity (Component m) (a m)) :
    Summable (fun m => (a m)^p) := by
  obtain ⟨_,x,_,hx,_,_,h⟩ := powers
  rw [show a = x from funext fun j => tendsto_nhds_unique (hd j) (hx j)]
  exact (h p hp hl).2

theorem terminal_power_sum {a : ℕ → ℝ} (hd : ∀ j, HasDensity (Member j) (a j)) :
    Summable (fun j => (a j)^(94772/100000:ℝ)) :=
  terminal_power_sum_of_order le_rfl (by norm_num) hd

theorem component_power_sum {a : ℕ → ℝ} (hd : ∀ m, HasDensity (Component m) (a m)) :
    Summable (fun m => (a m)^(94772/100000:ℝ)) :=
  component_power_sum_of_order le_rfl (by norm_num) hd

/-- The same moment works simultaneously for every dominated family,
including arbitrary terminal and component subfamilies. -/
theorem interpolate {a p : ℕ → ℝ} {u : ℝ} (hp : HasSum p u)
    (hl : ∀ i, 0 ≤ p i) (hu : ∀ i, p i ≤ a i)
    (ha : Summable fun i => (a i)^(94772/100000:ℝ)) :
    u ≤ Plan.Paced.moment (5228/100000) a * (∑' i, p i^2)^(5228/105228:ℝ) := by
  simpa only [show (5228/100000:ℝ)/(1+5228/100000) = 5228/105228 by norm_num] using
    Plan.Paced.interpolate (d := 5228/100000) (by norm_num) (by norm_num) hp hl hu
      (by rw [show (1:ℝ)-5228/100000=94772/100000 by norm_num]; exact ha)

end Collatz.Barrier.Strong.Factor.Tight
