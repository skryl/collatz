import Collatz.HarmonicBase

/-!
# The upper endpoint in the harmonic identity

At the dyadic endpoint the two adjacent intervals occupy at most
two complete parity periods. The absolute first moment over one
period bounds both weighted sums, uniformly in the clock.
-/

namespace Collatz.Harmonic

open Finset Filter Topology

/-- Absolute mass of a normalized parity average over one period. -/
theorem f_period_mass (m : ℕ) (hm : 0 < m) :
    (∑ n ∈ range (2^m), |f m n|) ≤ (2:ℝ)^m / Real.sqrt m := by
  have h := (div_le_iff₀ (by positivity)).mp (Clock.oddInputs_abs_mean_le_half m)
  have he (n : ℕ) : |f m n| = 2 * |(oddInputs m n:ℝ) - m/2| / m := by
    rw [f, Bias.excess, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m),
      show 2 * (oddInputs m n:ℝ) - m = 2 * ((oddInputs m n:ℝ) - m/2) by ring,
      abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  simp_rw [he, ← sum_div, ← mul_sum]
  calc
    _ ≤ 2 * (Real.sqrt m / 2 * (2:ℝ)^m) / m := by gcongr
    _ = _ := by
      rw [div_eq_div_iff (by positivity) (by positivity)]
      nlinarith only [congrArg (fun z : ℝ => z * 2^m)
        (Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) m))]

/-- A bound for L using the absolute mass up to the end of both intervals. -/
theorem abs_L_le_sum (g : ℕ → ℝ) (A N : ℕ) (hA : 0 < A) (hN : 3*A ≤ N) :
    |L g A| ≤ (∑ n ∈ range N, |g n|) / A / 2 := by
  have split (u : ℕ → ℝ) :
      J u A (2*A) + J u (2*A) (3*A) = J u A (3*A) :=
    sum_Ico_consecutive _ (by omega : A ≤ 2*A) (by omega : 2*A ≤ 3*A)
  have hj (a b : ℕ) : |J g a b| ≤ J (fun n => |g n|) a b := by
    unfold J
    apply (abs_sum_le_sum_abs _ _).trans_eq
    simp only [abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
  rw [L, ← split g, show ∀ x y : ℝ, x - (x+y)/2 = (x-y)/2 by intros; ring,
    abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply (abs_sub _ _).trans
  apply (add_le_add (hj _ _) (hj _ _)).trans
  rw [split, J, sum_div]
  have hs : Ico A (3*A) ⊆ range N := fun n hn =>
    mem_range.mpr ((mem_Ico.mp hn).2.trans_le hN)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity))
  exact sum_le_sum fun _ hn =>
    div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
      (Nat.cast_le.mpr (mem_Ico.mp hn).1)

/-- The explicit upper-end error decays at least as fast as the
inverse square root of the number of shortcut steps. -/
theorem high_bound (m : ℕ) (hm : 0 < m) :
    |L (f m) (2^(m-1))| ≤ 2 / Real.sqrt m := by
  have hp : (2:ℕ)^m = 2 * 2^(m-1) := by rw [← pow_succ', Nat.sub_add_cancel hm]
  have hr (n : ℕ) : f m (2^m + n) = f m n := by
    unfold f Bias.excess
    rw [Nat.add_comm]
    simp only [show oddInputs m (n + 2^m) = oddInputs m n by
      simpa only [mul_one] using oddInputs_lift m n 1]
  apply (abs_L_le_sum (f m) (2^(m-1)) (2^m+2^m) (by positivity) (by omega)).trans
  rw [sum_range_add]
  simp_rw [hr]
  apply (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (add_le_add (f_period_mass m hm) (f_period_mass m hm)) (by positivity))
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq
  have he : (2:ℝ)^m = 2 * 2^(m-1) := by exact_mod_cast hp
  rw [Nat.cast_pow, Nat.cast_ofNat, he]
  field_simp
  ring

/-- Vanishing of the dyadic high endpoint in the signed identity. -/
theorem high : Tendsto (fun m : ℕ => L (f m) (2^(m-1))) atTop (𝓝 0) := by
  have hlim : Tendsto (fun m : ℕ => 2 / Real.sqrt m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hlim
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  exact high_bound m hm

end Collatz.Harmonic
