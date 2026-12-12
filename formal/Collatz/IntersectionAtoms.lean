import Collatz.IntersectionClock
import Collatz.PhaseCompare
import Collatz.PhaseMeet
import Collatz.PhaseComponentMass

/-!
# No single first entrance has appreciable mass at large barriers
-/

namespace Collatz.Intersection

open Finset Filter Topology Clock Mean Function
open scoped Classical

open Phase Branch

/-- Choosing one fixed barrier controls all landing atoms, including avoidance,
at once for all sufficiently large samples. -/
theorem small_atoms {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ R : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ y, frequency (first R) N y ≤ δ := by
  let c : ℝ := 101/100
  let p : ℝ := 9659067/10000000
  obtain ⟨K,_,hb⟩ := limiting_landing c (by norm_num [c])
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num [c,p] : 0 ≤ c*p) (by norm_num [c,p])
  have hq := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num [c] : 0 ≤ c/2) (by norm_num [c])
  have ht : Tendsto (fun R : ℕ => K*((c*p)^R+(c/2)^R)) atTop (𝓝 0) := by
    simpa using (hp.add hq).const_mul K
  have he := half_pos hd
  filter_upwards [ht.eventually_lt_const he, eventually_ge_atTop 8] with R hr hr'
  obtain ⟨N₀,hN₀⟩ := landing_uniform R (δ/2) he
  filter_upwards [eventually_ge_atTop N₀] with N hn
  intro y
  obtain ⟨l,_,hl⟩ := landing_density R {y}
  have hc := hb R hr' {y} l hl
  have hu : l ≤ δ/2 := by
    simp only [card_singleton,Nat.cast_one] at hc
    apply le_trans hc
    refine le_trans (le_of_eq ?_) hr.le
    rw [mul_pow, div_pow c 2, mul_assoc, mul_add, mul_one_div]
  have hh := (abs_le.mp (hN₀ N hn {y} l hl)).2
  have hle : count (fun n => first R n = y) N ≤ count (BadLanding R {y}) N := by
    apply count_mono
    intro n _ _ h i hi
    exact mem_singleton.mpr ((first_eq hi).symm.trans h)
  refine le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hle)
    (by positivity : 0 ≤ (N:ℝ))) ?_
  linarith only [hu,hh]

theorem first_zero {R n : ℕ} (h : ¬ Lands R n) : first R n = 0 :=
  ite_eq_right h

theorem first_match_bound {R N : ℕ} {δ : ℝ} (hd : 0 ≤ δ)
    (h : ∀ y, frequency (first R) N y ≤ δ) : matchRate (first R) (first R) N ≤ δ := by
  let s := (Icc 1 N).image (first R)
  rw [match_sum _ _ _ s fun _ hn => mem_image_of_mem _ hn]
  refine le_trans (sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (h y)
    (by unfold frequency; positivity)) ?_
  rw [← mul_sum]
  exact mul_le_of_le_one_right hd (frequency_sum _ _ _)

variable {a : ℕ → ℝ} {R m : ℕ} {b δ : ℝ}

theorem retained_mass (ha : HasDensity (Component m) (a m))
    (hb : HasDensity (Retained R m) b)
    (h : ∀ᶠ N : ℕ in atTop, ∀ y, frequency (first R) N y ≤ δ) :
    0 ≤ a m - b ∧ a m - b ≤ δ := by
  refine ⟨sub_nonneg.mpr (Branch.density_mono hb ha fun _ _ t => t.2.2),?_⟩
  apply le_of_tendsto (Tendsto.sub ha hb)
  filter_upwards [h] with N hn
  have hs : count (Component m) N ≤ count (Retained R m) N +
      count (fun n => first R n = 0) N := by
    refine le_trans (count_mono ?_) (count_or_le _ _ _)
    intro n hp _ he
    by_cases hl : Lands R n
    · exact .inl ⟨hp,hl,he⟩
    · exact .inr (first_zero hl)
  change (count (Component m) N:ℝ)/N - (count (Retained R m) N:ℝ)/N ≤ δ
  rw [← sub_div]
  apply le_trans _ (hn 0)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact sub_le_iff_le_add'.mpr (by exact_mod_cast hs)

theorem large_mass (ha : HasDensity (Component m) (a m))
    (h : ∀ᶠ N : ℕ in atTop, ∀ y, frequency (first R) N y ≤ δ)
    (hm : 2^R < m) : a m ≤ δ := by
  apply le_of_tendsto ha
  filter_upwards [h] with N hn
  apply le_trans _ (hn 0)
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (count_mono ?_)) (by positivity)
  intro n _ _ he
  apply first_zero
  intro hl
  exact hm.not_ge ((show least n = m from he) ▸ least_low hl)

end Collatz.Intersection
