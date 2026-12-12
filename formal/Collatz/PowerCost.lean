import Collatz.PowerFinite
import Collatz.QuadraticGaps
import Collatz.CarryUniform

/-!
# The sharp excess cost of the uniform inverse tests for power lists
-/

namespace Collatz.PowerList

open Finset Function Filter Topology Carry Carry.Forced Deadline
open scoped Classical

/-- Least extra bit allowance, common to all normalized powers through J. -/
noncomputable def extra (J : ℕ) : ℕ :=
  (range (J+1)).sup fun j => bitsNeeded j - rank j

theorem extra_le_iff (J w : ℕ) :
    extra J ≤ w ↔ ∀ j ≤ J, bitsNeeded j ≤ w+rank j := by
  simp only [extra, Finset.sup_le_iff, mem_range, Nat.lt_succ_iff, Nat.sub_le_iff_le_add]

theorem enough {j J : ℕ} (hj : j ≤ J) : bitsNeeded j ≤ extra J + rank j :=
  (extra_le_iff J _).mp le_rfl j hj

/-- Exact optimality within the uniform numerator test, even when
allowing a separate observation time for each depth and ignoring an
initial interval of targets. -/
theorem extra_iff_tail (J w : ℕ) :
    extra J ≤ w ↔ ∀ j ≤ J, ∃ t : ℕ, ∀ᶠ y : ℕ in atTop,
      y%3 ≠ 0 → Near j t (w + rank j) y := by
  simp only [extra_le_iff, bits_iff_some_time]

theorem extra_le_four (J : ℕ) : extra J ≤ 4*J := by
  apply (extra_le_iff _ _).mpr
  intro j hj
  exact (all_bits j).trans ((Nat.mul_le_mul_left _ hj).trans (Nat.le_add_right _ _))

theorem rank_interval (j : ℕ) :
    (rank j:ℝ) ≤ Clock.alpha * j ∧ Clock.alpha * j < (rank j:ℝ) + 1 := by
  obtain ⟨h₁,h₂⟩ := rank_bounds j
  rw [← pow_succ] at h₂
  have hlo : (2:ℝ)^rank j ≤ 3^j := by exact_mod_cast h₁
  have hhi : (3:ℝ)^j < 2^(rank j + 1) := by exact_mod_cast h₂
  have hs := Real.log_le_log (by positivity) hlo
  have ht := Real.log_lt_log (by positivity) hhi
  rw [Real.log_pow,Real.log_pow] at hs ht
  rw [Nat.cast_add,Nat.cast_one] at ht
  have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Clock.alpha, div_mul_eq_mul_div, mul_comm (Real.log 3)]
  exact ⟨(le_div_iff₀ hpos).mpr hs,(div_lt_iff₀ hpos).mpr ht⟩

theorem extra_strict {κ : ℝ} (hκ : 1 < κ) (he : entropy κ = Real.log 3)
    {J : ℕ} (hJ : 0 < J) : κ - Clock.alpha < (extra J:ℝ)/J := by
  have hpos : (0:ℝ) < J := by positivity
  have hw := (lt_div_iff₀ hpos).mp (worst_strict hJ hκ he)
  have hu : (worst J : ℝ) ≤ (extra J:ℝ) + rank J := by
    exact_mod_cast (worst_le_bits J).trans (enough le_rfl)
  apply (lt_div_iff₀ hpos).mpr
  linarith only [hw,hu,(rank_interval J).1]

private theorem upper_line {κ b : ℝ} (hκ : 1 < κ) (he : entropy κ = Real.log 3)
    (hb : κ - Clock.alpha < b) :
    ∃ C : ℝ, ∀ J : ℕ, (extra J:ℝ) ≤ C + b*J := by
  have hpos : 0 < b := by
    have hm : Clock.alpha < κ :=
      (div_lt_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mpr (root_growth hκ he)
    linarith
  have hlim := (bits_limit hκ he).eventually
    (gt_mem_nhds (show κ < b + Clock.alpha by linarith))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hlim.and (eventually_gt_atTop (0:ℕ)))
  refine ⟨4*(N:ℝ)+1,?_⟩
  intro J
  obtain ⟨j,hj,hmax⟩ := Finset.exists_mem_eq_sup (range (J+1)) (by simp)
    (fun j => bitsNeeded j - rank j)
  change extra J = bitsNeeded j - rank j at hmax
  have hjJ : (j:ℝ) ≤ J := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hj)
  have hbJ := mul_le_mul_of_nonneg_left hjJ hpos.le
  by_cases hn : N ≤ j
  · obtain ⟨hj',hjp⟩ := hN j hn
    have hc : (bitsNeeded j:ℝ) < (b + Clock.alpha) * j :=
      (div_lt_iff₀ (by positivity : (0:ℝ) < j)).mp hj'
    rcases le_total (rank j) (bitsNeeded j) with h|h
    · rw [hmax,Nat.cast_sub h]
      linarith only [hc,(rank_interval j).2,hbJ,Nat.cast_nonneg (α := ℝ) N]
    · rw [hmax,Nat.sub_eq_zero_of_le h,Nat.cast_zero]
      positivity
  · have hu : (extra J:ℝ) ≤ 4 * (N:ℝ) := by
      exact_mod_cast (show extra J ≤ 4*N from hmax ▸
        ((Nat.sub_le _ _).trans ((all_bits j).trans (Nat.mul_le_mul_left _ (by omega)))))
    linarith only [hu,mul_nonneg hpos.le (Nat.cast_nonneg (α := ℝ) J)]

theorem extra_limit {κ : ℝ} (hκ : 1 < κ) (he : entropy κ = Real.log 3) :
    Tendsto (fun J : ℕ => (extra J:ℝ)/J) atTop (𝓝 (κ - Clock.alpha)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [eventually_gt_atTop (0:ℕ)] with J hJ
    exact ha.trans (extra_strict hκ he hJ)
  · intro b hb
    obtain ⟨r,hr,hb'⟩ := exists_between hb
    obtain ⟨C,hC⟩ := upper_line hκ he hr
    have ht : Tendsto (fun J : ℕ => C/(J:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    filter_upwards [ht.eventually (gt_mem_nhds (sub_pos.mpr hb')),
      eventually_gt_atTop (0:ℕ)] with J h hJ
    have hpos : (0:ℝ) < J := by positivity
    have hl : C < (b-r)*J := (div_lt_iff₀ hpos).mp h
    apply (div_lt_iff₀ hpos).mpr
    linarith only [hl,hC J]

theorem cost_bounds {κ : ℝ} (hκ : 1 < κ) (he : entropy κ = Real.log 3) :
    0.05683161 < κ - Clock.alpha ∧ κ - Clock.alpha < 0.05683163 := by
  obtain ⟨hl,hu⟩ := root_bounds hκ he
  have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hal : 1.584962498 < Clock.alpha :=
    (lt_div_iff₀ hpos).mpr (by linarith only [Real.log_two_lt_d9,Real.log_three_gt_d9])
  have hau : Clock.alpha < 1.584962504 :=
    (div_lt_iff₀ hpos).mpr (by linarith only [Real.log_two_gt_d9,Real.log_three_lt_d9])
  constructor <;> linarith only [hl,hu,hal,hau]

end Collatz.PowerList
