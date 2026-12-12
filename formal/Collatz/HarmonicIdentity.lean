import Collatz.HarmonicFlow
import Collatz.HarmonicPrefix
import Collatz.HarmonicSum
import Collatz.HarmonicHigh
import Collatz.HarmonicFlat
import Collatz.HarmonicComponent

/-!
# A single harmonic parity from time averages at a fixed lower scale
-/

namespace Collatz.Harmonic

open Finset Filter Topology Collatz.Clock Collatz.Mean
open scoped Classical

open Collatz.Passage

noncomputable def constant := Real.log 2 - Real.log 3 / 2

theorem constant_pos : 0 < constant := by
  have h := Real.log_lt_log (by norm_num : (0:ℝ)<3) (by norm_num : (3:ℝ)<2^2)
  rw [Real.log_pow,Nat.cast_ofNat] at h
  unfold constant
  linarith only [h]

private theorem trim (A : ℕ) (ha : 0 < A) :
    Tendsto (fun m => bias m - J (sign m) (2*A) (2^m) / m) atTop (𝓝 0) := by
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
    ?_ (tendsto_const_div_atTop_nhds_zero_nat (↑(2*A:ℕ)+1:ℝ))
  filter_upwards [eventually_ge_atTop (2*A)] with m hm
  have hh := hm.trans (Nat.lt_two_pow_self.le : m ≤ 2^m)
  have hk : 1 ≤ 2*A := by omega
  have ht : 1 ≤ (2:ℕ)^m := by omega
  have hv (n : ℕ) (hn : 1 ≤ n) : |sign m n / n| ≤ 1 := by
    rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
    exact (div_le_one (Nat.cast_pos.mpr hn)).mpr
      ((sign_bound m n).trans (Nat.one_le_cast.mpr hn))
  have hl : |J (sign m) 1 (2*A)| ≤ (↑(2*A:ℕ):ℝ) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
      (s := Ico 1 (2*A)) fun n hn => hv n (mem_Ico.mp hn).1).trans ?_)
    rw [sum_const, nsmul_eq_mul,mul_one, Nat.card_Ico]
    exact Nat.cast_le.mpr (Nat.sub_le _ _)
  have he : (∑ n ∈ Icc 1 (2^m), sign m n / n) =
      J (sign m) 1 (2*A) + J (sign m) (2*A) (2^m) + sign m (2^m)/(↑(2^m:ℕ):ℝ) := by
    have hs : Icc (1:ℕ) (2^m) = Ico 1 (2^m+1) := by
      ext i
      rw [mem_Icc,mem_Ico,Nat.lt_succ_iff]
    rw [hs,sum_Ico_succ_top ht,J,J,sum_Ico_consecutive _ hk hh]
  simp only [Function.comp_apply]
  rw [bias,he,← sub_div,add_right_comm,add_sub_cancel_right,abs_div,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)]
  exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add hl (hv _ ht)))
    (by positivity)

private theorem abslim {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0)) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ m : ℕ in atTop, |u m| ≤ r := by
  have hh := hu.abs
  rw [abs_zero] at hh
  filter_upwards [hh.eventually (gt_mem_nhds hr)] with m hm
  exact hm.le

/-- Take the large observation time limit at each fixed lower boundary.
The subsequent error vanishes as that boundary is raised. -/
theorem boundary (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ A : ℕ in atTop, ∀ᶠ m : ℕ in atTop, |bias m - L (f m) A| ≤ ε := by
  let r := ε/4
  have hr : 0 < r := by unfold r; positivity
  have htop : Tendsto (fun A : ℕ => 3*A) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun A => show A ≤ 3*A by omega) tendsto_id
  have hl := htop.eventually (summation prefix_bound r hr)
  have hs : Tendsto (fun A : ℕ => 2/(A:ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  filter_upwards [hl,eventually_gt_atTop 0,hs.eventually (gt_mem_nhds hr)] with A hA ha hs'
  filter_upwards [abslim (trim A ha) hr,abslim high hr,eventually_gt_atTop A] with m ht hh hm
  have hp := ha.trans hm
  have hu : A ≤ 2^(m-1) := le_trans (show A ≤ m-1 by omega) Nat.lt_two_pow_self.le
  have hf := flow hp ha hu
  rw [←pow_succ' 2 (m-1), Nat.sub_add_cancel hp] at hf
  have hu' := abs_le.mp (hA (3*(2^(m-1))) m)
  rw [abs_le] at hf ht hh ⊢
  unfold r at *
  constructor <;> linarith only [hu'.1,hu'.2,ht.1,ht.2,hh.1,hh.2,hf.1,hf.2,hs',he]

/-- The residual test can be taken on component representatives at
a fixed finite scale. No local limit theorem enters the proof. -/
theorem identity (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ A : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
      |bias m - constant * avg A (rep m)| ≤ ε := by
  have he' : 0 < ε/3 := by positivity
  filter_upwards [boundary _ he',flat_boundary _ he'] with A ha hA
  filter_upwards [ha,abslim (swap_L A) he'] with m hm hs
  have hf := hA (rep m) (rep_bound m) (rep_step m)
  unfold constant
  rw [abs_le] at hm hs hf ⊢
  constructor <;> linarith only [hm.1,hm.2,hs.1,hs.2,hf.1,hf.2]

private theorem swap_avg (A : ℕ) :
    Tendsto (fun m => avg A (rep m) - avg A (f m)) atTop (𝓝 0) := by
  have ht := (tendsto_finsetSum (range A) (fun n _ => (swap n).neg)).div_const (A:ℝ)
  simpa only [neg_zero, neg_sub, sum_const_zero,sum_sub_distrib,sub_div,zero_div,avg] using ht

theorem fixed_prefix (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ A : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
      |bias m - constant * avg A (f m)| ≤ ε := by
  filter_upwards [identity _ (half_pos he)] with A ha
  have ht := (swap_avg A).const_mul constant
  rw [mul_zero] at ht
  filter_upwards [ha,abslim ht (half_pos he)] with m hm hs
  rw [abs_le] at hm hs ⊢
  constructor <;> linarith only [hm.1,hm.2,hs.1,hs.2]

end Collatz.Harmonic
