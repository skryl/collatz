import Collatz.ClockModel
import Collatz.ClockStep

/-!
# Initial frequency estimate for passage clocks

For each fixed finite rank window the clock values are bounded, with
no growth assumption on the clock outside that window. The lower cutoff
on the sample size only depends on convergence of the label average.
-/

namespace Collatz.Clock

open Finset Filter Topology Collatz.Passage
open scoped Classical

noncomputable def wave (P : ℕ → Prop) (s : ℕ → ℝ) (u θ : ℝ) (n : ℕ) : ℝ :=
  if P n then (1 + Real.cos (θ+u*s n))/2 else 0

private theorem cos_bound (θ : ℝ) : (1 + Real.cos θ)/2 ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨hl, hu⟩ := abs_le.mp (Real.abs_cos_le_one θ)
  constructor <;> linarith only [hl, hu]

/-- A label invariant before passage and an additive clock produce
a bounded test with increments multiplied by the frequency. -/
theorem wave_test {R : ℕ} {a b : ℝ} {P : ℕ → Prop} {s : ℕ → ℝ}
    (hp : ∀ n, 2^R < n → (P n ↔ P (shortcut n)))
    (hs : ∀ n, 2^R < n → P n → s n = s (shortcut n) + (a + b * (n%2 : ℕ)))
    (u : ℝ) : Test R (u*a) (u*b) (wave P s u) := by
  constructor
  · intro z n
    unfold wave
    split
    · exact cos_bound _
    · exact ⟨le_rfl, zero_le_one⟩
  · intro z n hn
    by_cases h : P n
    · rw [wave, wave, ite_eq_left h, ite_eq_left ((hp n hn).mp h), hs n hn h]
      rw [show z + u * (s (shortcut n) + (a + b * (n%2 : ℕ))) =
        z + (u*a + u*b*(n%2 : ℕ)) + u*s (shortcut n) by ring]
    · rw [wave, wave, ite_eq_right h, ite_eq_right (mt (hp n hn).mpr h)]

private theorem wave_phase {P : ℕ → Prop} {s : ℕ → ℝ} {u θ c x : ℝ} (n : ℕ) :
    |wave P s u (θ-u*c*x) n - (if P n then 1 else 0)*((1+Real.cos θ)/2)| ≤
      |u| * |s n - c*x| := by
  by_cases h : P n
  · rw [wave, ite_eq_left h, ite_eq_left h, one_mul, ← sub_div, add_sub_add_left_eq_sub,
      abs_div, abs_of_pos (show (0:ℝ) < 2 by norm_num)]
    apply (half_le_self (abs_nonneg _)).trans
    apply (Real.abs_cos_sub_cos_le _ _).trans
    rw [show θ-u*c*x + u*s n - θ = u*(s n - c*x) by ring, abs_mul]
  · rw [wave, ite_eq_right h, ite_eq_right h, zero_mul, sub_self, abs_zero]
    positivity

private theorem wave_avg {P : ℕ → Prop} {s : ℕ → ℝ} {u θ c x D : ℝ}
    {N : ℕ} (hN : 0 < N) (hd : ∀ n < N, |s n - c*x| ≤ D) :
    |avg N (wave P s u (θ-u*c*x)) -
      avg N (fun n => if P n then 1 else 0) * ((1+Real.cos θ)/2)| ≤ |u| * D := by
  unfold avg
  rw [div_mul_eq_mul_div, sum_mul, ← sub_div, abs_div,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N), ← sum_sub_distrib,
    div_le_iff₀ (by positivity)]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b := ∑ _n ∈ range N, |u| * D)
  · exact sum_le_sum fun n hn =>
      (wave_phase n).trans (mul_le_mul_of_nonneg_left (hd n (mem_range.mp hn)) (abs_nonneg _))
  · rw [sum_const, card_range, nsmul_eq_mul, mul_comm]

private theorem damped_phase {h v u x θ : ℝ} (hh : h ∈ Set.Icc (0:ℝ) 1)
    (hv : 0 ≤ v) (hx : 0 ≤ x) :
    |h * ((1 + Real.cos θ)/2) - model h v u x θ| ≤ v*u^2*x := by
  have hz : 0 ≤ v*u^2*x := by positivity
  have he : |1 - Real.exp (-(v*u^2*x))| ≤ v*u^2*x := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hz)))]
    linarith only [Real.add_one_le_exp (-(v*u^2*x))]
  unfold model
  rw [← mul_sub, ← sub_div, add_sub_add_left_eq_sub,
    show Real.cos θ - Real.cos θ * Real.exp (-(v*u^2*x)) =
      Real.cos θ * (1 - Real.exp (-(v*u^2*x))) by ring,
    abs_mul, abs_of_nonneg hh.1]
  apply (mul_le_of_le_one_left (abs_nonneg _) hh.2).trans
  rw [abs_div, abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  apply (half_le_self (abs_nonneg _)).trans
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans he

/-- The lower sample cutoff can be chosen before the upper rank
window. Only the usable frequency interval depends on that window. -/
theorem wave_base (P : ℕ → Prop) (s : ℕ → ℝ) (c v : ℝ)
    {h : ℝ} (hh : h ∈ Set.Icc (0:ℝ) 1) (hv : 0 ≤ v)
    (hp : Tendsto (fun N => avg N (fun n => if P n then 1 else 0)) atTop (𝓝 h))
    (ε : ℝ) (he : 0 < ε) :
    ∃ N₀ : ℕ, ∀ V : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ N ≥ N₀, ∀ x : ℕ, x ≤ 2*V → N ≤ 2^x →
      ∀ u θ : ℝ, |u| ≤ δ →
        |avg N (wave P s u (θ-u*c*x)) - model h v u x θ| ≤ ε := by
  obtain ⟨N₀, h₀⟩ := Metric.tendsto_atTop.mp hp (ε/3) (by positivity)
  refine ⟨N₀+1, ?_⟩
  intro V
  let S := ∑ n ∈ range (2^(2*V)), |s n|
  let L : ℝ := ((2*V:ℕ):ℝ)
  let D := 1 + S + |c| * L + v*L
  have hS : 0 ≤ S := sum_nonneg fun _ _ => abs_nonneg _
  have hL : 0 ≤ L := Nat.cast_nonneg _
  have hD : 0 < D := by unfold D; positivity
  refine ⟨min 1 (ε/3/D), by positivity, ?_⟩
  intro N hN x hx hn u θ hu
  have hx' : (x:ℝ) ≤ L := Nat.cast_le.mpr hx
  have hu₁ := hu.trans (min_le_left _ _)
  have huD : |u| * D ≤ ε/3 := (le_div_iff₀ hD).mp (hu.trans (min_le_right _ _))
  have hs (n : ℕ) (hn' : n < N) : |s n - c*x| ≤ D := by
    have hm : n ∈ range (2^(2*V)) :=
      mem_range.mpr (hn'.trans_le (hn.trans (Nat.pow_le_pow_right (by decide) hx)))
    have hsn : |s n| ≤ S := single_le_sum (f := fun n => |s n|) (fun _ _ => abs_nonneg _) hm
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) x)]
    unfold D
    linarith only [hsn, mul_le_mul_of_nonneg_left hx' (abs_nonneg c), mul_nonneg hv hL]
  have h₁ := (wave_avg (P := P) (u := u) (θ := θ) (by omega : 0 < N) hs).trans huD
  have h₂ : |avg N (fun n => if P n then 1 else 0) * ((1+Real.cos θ)/2) -
      h * ((1+Real.cos θ)/2)| ≤ ε/3 := by
    have hlim := h₀ N (by omega)
    rw [Real.dist_eq] at hlim
    rw [← sub_mul, abs_mul, abs_of_nonneg (cos_bound θ).1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (cos_bound θ).2).trans hlim.le
  have h₃ : |h * ((1+Real.cos θ)/2) - model h v u x θ| ≤ ε/3 := by
    have hvx : v*x ≤ D := by
      unfold D
      linarith only [mul_le_mul_of_nonneg_left hx' hv, hS, mul_nonneg (abs_nonneg c) hL]
    have hu₂ : u^2 ≤ |u| := by
      rw [← sq_abs, sq]
      exact mul_le_of_le_one_right (abs_nonneg _) hu₁
    apply (damped_phase hh hv (Nat.cast_nonneg _)).trans
    rw [show v*u^2*x = u^2*(v*x) by ring]
    exact (mul_le_mul hu₂ hvx (by positivity) (abs_nonneg _)).trans huD
  apply (abs_sub_le _ _ _).trans
  exact (add_le_add h₁ ((abs_sub_le _ _ _).trans (add_le_add h₂ h₃))).trans (by linarith)

end Collatz.Clock
