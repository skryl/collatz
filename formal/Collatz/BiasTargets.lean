import Collatz.BiasRates
import Collatz.BiasPower
import Collatz.PassageUniform

/-!
# Tightness over the countable family of fixed targets
-/

namespace Collatz.Bias

open Finset Filter Topology Collatz.Clock Collatz.Mean
open scoped Classical

/-- A changing event is rare if its restriction to each fixed
positive target's visiting set is rare. No uniformity in the target
and no assumptions on the decomposition into orbits are needed. -/
theorem Rare.of_targets {P : ℕ → ℕ → Prop}
    (h : ∀ z, 0 < z → Rare (fun N n => ReachesShortcut z n ∧ P N n)) :
    Rare P := by
  refine tendsto_order.mpr ⟨fun b hb => Eventually.of_forall
    (fun _ => hb.trans_le (by positivity)),?_⟩
  intro ε hε
  obtain ⟨K,_,ha⟩ := Passage.uniform_avoidance (99/100) (by norm_num)
  have hs : Tendsto (fun i : ℕ => K * ((99:ℝ)/100)^i) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 99/100) (by norm_num)).const_mul K
  obtain ⟨R,hr⟩ := (hs.eventually (gt_mem_nhds (half_pos hε))).exists
  let U := fun N n => ∃ z, 0 < z ∧ z ≤ 2^R ∧ ReachesShortcut z n ∧ P N n
  have hu : Rare U := Rare.finite (p := fun z N n => ReachesShortcut z n ∧ P N n) _ h
  unfold Rare at hu
  filter_upwards [eventually_ge_atTop (1:ℕ),hu.eventually (gt_mem_nhds (half_pos hε))]
    with N hn hN
  let V := Descent.Avoids R (128*(N.log2+1))
  have hsub : count (P N) N ≤ count (U N) N + count V N := by
    refine le_trans (count_mono ?_) (count_or_le _ _ _)
    intro n hl _ hp
    by_cases hv : V n
    · exact Or.inr hv
    unfold V Descent.Avoids at hv
    push Not at hv
    obtain ⟨i,_,hi⟩ := hv
    exact Or.inl ⟨_,iter_pos hl i,hi,⟨i,rfl⟩,hp⟩
  have hp : (0:ℝ) < N := Nat.cast_pos.mpr hn
  have h₁ : (count (P N) N:ℝ) ≤ count (U N) N + (count V N:ℝ) := by exact_mod_cast hsub
  have h₂ : (count V N:ℝ)/N < ε/2 := by
    apply (div_lt_iff₀ hp).mpr
    have h₃ : (count V N:ℝ) ≤ K * N * (99/100)^R := ha R N
    rw [mul_right_comm] at h₃
    exact lt_of_le_of_lt h₃ (mul_lt_mul_of_pos_right hr hp)
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right h₁ hp.le) ?_
  rw [add_div]
  linarith only [h₂,hN]

/-- A deviation of either first-visit clock, restricted to visiting starts. -/
def Bad (w : ℕ → ℝ) (z N n : ℕ) : Prop :=
  ReachesShortcut z n ∧
    (w N < |(shortcutVisit z n:ℝ) - rate 1 0 * bits N| ∨
      w N < |(oddVisit z n:ℝ) - rate 0 1 * bits N|)

theorem bad_rare {w : ℕ → ℝ}
    (hw : Tendsto (fun N => w N / Real.sqrt (bits N)) atTop atTop)
    {z : ℕ} (hz : 0 < z) : Rare (Bad w z) := by
  obtain ⟨h,hh,hd,_⟩ := shortcut_targets hz
  apply ((clock_rare (shortcut_tracks hz) hh hd hw).union
    (clock_rare (odd_tracks hz) hh hd hw)).sub
  filter_upwards with N n _ _ hn
  exact and_or_left.mp hn

theorem slack_atTop {w : ℕ → ℝ}
    (hw : Tendsto (fun N => w N / Real.sqrt (bits N)) atTop atTop) :
    Tendsto w atTop atTop := by
  apply (hw.atTop_mul_atTop₀ sqrt_bits_atTop).congr
  intro N
  exact div_mul_cancel₀ _ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (bits_pos N))).ne'

theorem double_rate : rate 1 0 = 2 * rate 0 1 := by
  unfold rate
  ring

end Collatz.Bias
