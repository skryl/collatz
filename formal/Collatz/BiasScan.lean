import Collatz.BiasAverage

/-!
# An integer-only test counting two successive odd inputs in a short time interval
-/

namespace Collatz.Bias

open Finset Filter Topology Collatz.Clock Collatz.Mean
open scoped Classical

/-- Compute the central observation time by comparing integers only. -/
def scanStart (N : ℕ) : ℕ :=
  Nat.findGreatest (fun t => 4^t ≤ 4^(bits N)*3^t) (5*bits N)

private theorem drift_positive : 0 < rate 1 0 := by
  unfold rate
  exact div_pos (by norm_num) drift_pos

theorem cutoff_equiv (N t : ℕ) :
    4^t ≤ 4^(bits N)*3^t ↔ (t:ℝ) ≤ rate 1 0 * bits N := by
  have hlog : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h : 4^t ≤ 4^(bits N)*3^t ↔ (4:ℝ)^t ≤ (4:ℝ)^(bits N)*3^t := by norm_cast
  rw [h, ← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow,hlog,
    rate,zero_div,add_zero,div_mul_eq_mul_div,one_mul,le_div_iff₀ drift_pos,drift,alpha]
  field_simp
  constructor <;> intro hv <;> linarith only [hv]

theorem scanStart_eq (N : ℕ) : scanStart N = center N := by
  have hl : 0 ≤ rate 1 0 * bits N := mul_nonneg drift_positive.le (by positivity)
  apply Nat.findGreatest_eq_iff.mpr
  simp only [cutoff_equiv, ← Nat.le_floor_iff hl]
  refine ⟨?_,fun _ => le_rfl,fun _ h _ => h.not_ge⟩
  have hh : (center N:ℝ) ≤ 5 * bits N :=
    (center_le N).trans (mul_le_mul_of_nonneg_right
      (by linarith only [rate_upper.2.1]) (Nat.cast_nonneg _))
  exact_mod_cast hh

/-- A length slightly larger than the square root of the bit length. -/
def scanLength (N : ℕ) : ℕ := ((bits N).sqrt+1) * bits (bits N)

theorem scanLength_pos (N : ℕ) : 0 < scanLength N :=
  Nat.mul_pos (Nat.succ_pos _) (bits_pos _)

theorem scanLength_grows :
    Tendsto (fun N => (scanLength N:ℝ) / Real.sqrt (bits N)) atTop atTop := by
  have hl : Tendsto (fun N => (bits (bits N):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (bits_atTop.comp bits_atTop)
  apply tendsto_atTop_mono _ hl
  intro N
  have hp := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (bits_pos N) : 0 < (bits N:ℝ))
  have hu : Real.sqrt (bits N) ≤ (↑((bits N).sqrt+1):ℝ) :=
    (Real.sqrt_le_iff.mpr ⟨by positivity,by exact_mod_cast (Nat.lt_succ_sqrt' (bits N)).le⟩)
  rw [scanLength,Nat.cast_mul,le_div_iff₀ hp,mul_comm]
  exact mul_le_mul_of_nonneg_right hu (by positivity)

/-- The count over all sampled pairs of start and time. -/
def scan (N : ℕ) :=
  ∑ n ∈ Icc 1 N, doubles (scanLength N) (shortcut^[scanStart N] n)

theorem scan_avg (N : ℕ) :
    average pairs N (scanLength N) = (scan N:ℝ) / ((scanLength N:ℝ) * N) := by
  rw [average,← Finset.sum_div, div_div,scan,scanStart_eq,Nat.cast_sum]
  rfl

theorem scan_exact (N : ℕ) :
    scan N = ∑ n ∈ Icc 1 N, ((range (scanLength N)).filter fun i =>
      shortcut^[scanStart N + i] n % 4 = 3).card := by
  unfold scan
  apply sum_congr rfl
  intro n _
  rw [doubles_eq]
  congr 1
  ext i
  rw [mem_filter,mem_filter,Nat.add_comm (scanStart N) i,Function.iterate_add_apply]

theorem scan_zero_iff :
    Tendsto (fun N => (scan N:ℝ) / ((scanLength N:ℝ) * N)) atTop (𝓝 0) ↔ Conjecture := by
  simpa only [scan_avg] using pairs_observable.zero_iff scanLength_grows

/-- A sparse comparison with natural numbers only. -/
theorem scan_iff :
    (∀ d K : ℕ, ∃ N ≥ K, d * scan N < scanLength N * N) ↔ Conjecture := by
  constructor
  · intro hs
    refine (pairs_observable.sparse_iff scanLength_grows).mp ?_
    intro ε hε
    obtain ⟨d,hd⟩ := exists_nat_gt (1/ε)
    have hp : 0 < (d:ℝ) := lt_trans (by positivity) hd
    refine frequently_atTop.mpr fun K => ?_
    obtain ⟨N,hN,hu⟩ := hs d (K+1)
    have hn : 0 < (scanLength N:ℝ) * N :=
      mul_pos (Nat.cast_pos.mpr (scanLength_pos N)) (Nat.cast_pos.mpr (by omega))
    refine ⟨N,by omega,scanLength N,le_rfl,?_⟩
    rw [scan_avg]
    apply lt_trans _ (show 1/(d:ℝ) < ε from
      (div_lt_iff₀ hp).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hε).mp hd))
    rw [div_lt_div_iff₀ hn hp, one_mul,mul_comm]
    exact_mod_cast hu
  · intro hc d K
    have h := (scan_zero_iff.mpr hc).const_mul (d:ℝ)
    rw [mul_zero] at h
    obtain ⟨N,hN,hu⟩ := ((eventually_ge_atTop (K+1)).and
      (h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)))).exists
    have hn : 0 < (scanLength N:ℝ) * N :=
      mul_pos (Nat.cast_pos.mpr (scanLength_pos N)) (Nat.cast_pos.mpr (by omega))
    rw [← mul_div_assoc, div_lt_iff₀ hn,one_mul] at hu
    exact ⟨N,by omega,by exact_mod_cast hu⟩

end Collatz.Bias
