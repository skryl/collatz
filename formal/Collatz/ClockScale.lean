import Mathlib.Analysis.Real.Sqrt
import Collatz.MeanApplication

/-!
# Scaling clocks by the binary rank

The natural counting convention uses the integers from one through N.
Finite parity averages use the integers from zero through N minus one.
The last lemma makes the endpoint correction uniform over moving tests.
-/

namespace Collatz.Clock

open Filter Topology
open scoped Classical

def bits (N : ℕ) : ℕ := N.log2 + 1

noncomputable def scale (c : ℝ) (s : ℕ → ℝ) (N n : ℕ) : ℝ :=
  (s n - c * bits N) / Real.sqrt (bits N)

theorem bits_pos (N : ℕ) : 0 < bits N := Nat.succ_pos _

theorem bits_atTop : Tendsto bits atTop atTop := by
  refine tendsto_atTop.mpr fun k => ?_
  filter_upwards [eventually_ge_atTop (2^k : ℕ)] with N hN
  have hl := (Nat.le_log2 ((Nat.two_pow_pos k).trans_le hN).ne').mpr hN
  exact hl.trans (Nat.le_succ _)

theorem sqrt_bits_atTop : Tendsto (fun N => Real.sqrt (bits N)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp bits_atTop)

theorem div_sqrt_bits (u : ℝ) :
    Tendsto (fun N => u / Real.sqrt (bits N)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop sqrt_bits_atTop

private theorem threshold_eq (k : ℕ → ℕ) (c : ℝ) (N : ℕ) :
    ((k N : ℝ) / bits N - c) * Real.sqrt (bits N) =
      ((k N : ℝ) - c * bits N) / Real.sqrt (bits N) := by
  have hp : 0 < (bits N : ℝ) := Nat.cast_pos.mpr (bits_pos N)
  rw [show (k N : ℝ) / bits N - c = ((k N : ℝ) - c * bits N) / bits N by
    rw [sub_div, mul_div_cancel_right₀ _ hp.ne']]
  rw [div_mul_eq_mul_div, mul_div_assoc, Real.sqrt_div_self, div_eq_mul_inv]

theorem threshold_atTop (k : ℕ → ℕ) {c c' : ℝ} (hc : c < c')
    (hk : Tendsto (fun N => (k N : ℝ) / bits N) atTop (𝓝 c')) :
    Tendsto (fun N => ((k N : ℝ) - c * bits N) / Real.sqrt (bits N)) atTop atTop :=
  ((hk.sub_const c).pos_mul_atTop (sub_pos.mpr hc) sqrt_bits_atTop).congr'
    (Eventually.of_forall (threshold_eq k c))

theorem threshold_atBot (k : ℕ → ℕ) {c c' : ℝ} (hc : c' < c)
    (hk : Tendsto (fun N => (k N : ℝ) / bits N) atTop (𝓝 c')) :
    Tendsto (fun N => ((k N : ℝ) - c * bits N) / Real.sqrt (bits N)) atTop atBot :=
  ((hk.sub_const c).neg_mul_atTop (sub_neg.mpr hc) sqrt_bits_atTop).congr'
    (Eventually.of_forall (threshold_eq k c))

/-- Transfer a moving test between the two conventions for sampling N integers. -/
theorem count_iff_avg (P : ℕ → ℕ → Prop) (hP : ∀ N, ¬ P N 0) (h : ℝ) :
    Tendsto (fun N => (count (P N) N : ℝ) / N) atTop (𝓝 h) ↔
    Tendsto (fun N => Passage.avg N (fun n => if P N n then 1 else 0)) atTop (𝓝 h) := by
  have hb : Tendsto (fun N : ℕ => 1 / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have he : Tendsto (fun N => Mean.flag (P N) N / N) atTop (𝓝 0) :=
    squeeze_zero (fun N => div_nonneg (Mean.flag_bound (P N) N).1 (Nat.cast_nonneg N))
      (fun N => div_le_div_of_nonneg_right (Mean.flag_bound (P N) N).2 (Nat.cast_nonneg N)) hb
  have hflag (N : ℕ) : (fun n => if P N n then (1 : ℝ) else 0) = Mean.flag (P N) := by
    funext n
    by_cases hn : 0 < n
    · simp [Mean.flag, hn]
    · have hz : n = 0 := by omega
      simp [hz, Mean.flag, hP]
  simp only [Mean.count_eq_avg, hflag]
  constructor
  · intro ha
    simpa using ha.sub he
  · intro ha
    simpa using ha.add he

end Collatz.Clock
