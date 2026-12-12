import Collatz.Mean
import Collatz.BlockTail

/-!
# Flattening averages under doubling

An arbitrary bounded error which vanishes on large merged windows
can be summed over full binary periods. For doubling we apply this
to the discrepancy between two neighbors and the shortcut of the first.
-/

namespace Collatz.Mean

open Finset
open scoped Classical

/-- The positive representatives used by the merger bound can be
shifted to the half-open interval beginning at zero. -/
private theorem merger_sum (t D : ℕ) :
    (∑ i ∈ range (2^t), if BalancedMerger t D i then (1:ℝ) else 0) =
      (count (BalancedMerger t D) (2^t) : ℝ) := by
  let g : ℕ → ℝ := fun i => if BalancedMerger t D i then 1 else 0
  have he : g (2^t) = g 0 := by
    have hp := balancedMerger_periodic t D 0
    rw [Nat.zero_add] at hp
    simp only [g, hp]
  have hs := (sum_range_succ g (2^t)).symm.trans (sum_range_succ' g (2^t))
  rw [he] at hs
  have hi : Icc 1 (2^t) = Ico 1 (2^t+1) := by
    ext i
    simp only [mem_Icc, mem_Ico]
    omega
  have hc : (∑ i ∈ Icc 1 (2^t), g i) = (count (BalancedMerger t D) (2^t) : ℝ) :=
    sum_boole _ _
  rw [hi, sum_Ico_eq_sum_range, Nat.add_sub_cancel] at hc
  simp_rw [Nat.add_comm 1] at hc
  exact (add_right_cancel hs).trans hc

private theorem merger_block {B t D : ℕ} {f : ℕ → ℝ}
    (hf : ∀ n, f n ∈ Set.Icc (0:ℝ) 1)
    (hm : ∀ n, B * 2^t ≤ n → BalancedMerger t D n → f n = 0)
    (z : ℕ) (hz : B ≤ z) :
    (∑ i ∈ range (2^t), f (z*2^t + i)) ≤
      2^t - (count (BalancedMerger t D) (2^t) : ℝ) := by
  rw [le_sub_iff_add_le, ← merger_sum, ← sum_add_distrib]
  have h (i : ℕ) (_ : i ∈ range (2^t)) :
      f (z*2^t + i) + (if BalancedMerger t D i then 1 else 0) ≤ 1 := by
    split
    · rename_i hi
      have hb : B * 2^t ≤ z*2^t + i := (Nat.mul_le_mul_right _ hz).trans (Nat.le_add_right _ _)
      have hu : BalancedMerger t D (z*2^t + i) := by
        rw [Nat.add_comm, Nat.mul_comm, balancedMerger_lift_iff]
        exact hi
      rw [hm _ hb hu, zero_add]
    · rw [add_zero]
      exact (hf _).2
  exact (sum_le_sum h).trans_eq (by simp)

/-- Sum an error supported on small inputs and on the exceptional
residues for balanced merger. This holds at every endpoint M. -/
theorem sum_merger_error (B t D M : ℕ) (f : ℕ → ℝ)
    (hf : ∀ n, f n ∈ Set.Icc (0:ℝ) 1)
    (hm : ∀ n, B * 2^t ≤ n → BalancedMerger t D n → f n = 0) :
    (∑ n ∈ range M, f n) ≤ (B+1 : ℝ) * 2^t +
      M * (1 - (count (BalancedMerger t D) (2^t) : ℝ) / 2^t) := by
  let δ : ℝ := 1 - (count (BalancedMerger t D) (2^t) : ℝ) / 2^t
  have hp : (0:ℝ) < 2^t := by positivity
  have hn : 0 ≤ δ := sub_nonneg.mpr ((div_le_one hp).mpr
    (by exact_mod_cast count_le (BalancedMerger t D) (2^t)))
  have hd : 2^t * δ = 2^t - (count (BalancedMerger t D) (2^t) : ℝ) := by
    unfold δ
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hp.ne']
  have full (l : ℕ) : (∑ n ∈ range ((B+l)*2^t), f n) ≤
      (B:ℝ) * 2^t + l * (2^t * δ) := by
    induction l with
    | zero =>
      exact (sum_le_sum fun n _ => (hf n).2).trans_eq (by simp)
    | succ l ih =>
      rw [← Nat.add_assoc, Nat.add_mul, one_mul, sum_range_add]
      refine (add_le_add ih (merger_block hf hm (B+l) (Nat.le_add_right _ _))).trans_eq ?_
      rw [← hd, Nat.cast_succ]
      ring
  let l := M / 2^t
  have hu : M ≤ (B+(l+1))*2^t := by
    have h₁ := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos t)).mp (Nat.lt_succ_self l)
    exact h₁.le.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
  apply (sum_le_sum_of_subset_of_nonneg (range_mono hu) fun n _ _ => (hf n).1).trans
  apply (full (l+1)).trans
  have hl : (l:ℝ) * 2^t ≤ M := by exact_mod_cast Nat.div_mul_le_self M (2^t)
  rw [Nat.cast_succ]
  change _ ≤ _ + M * δ
  linarith only [mul_le_mul_of_nonneg_right hl hn, hd,
    Nat.cast_nonneg (α := ℝ) (count (BalancedMerger t D) (2^t))]

private theorem paired (N : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ range (2*N), f i) = ∑ n ∈ range N, (f (2*n) + f (2*n+1)) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, sum_range_succ, ih, add_assoc]

/-- A finite doubling estimate at any choice of merger time. -/
theorem double_bound {B : ℕ} {f : ℕ → ℝ} (hf : Label B f)
    (t N : ℕ) (hN : 0 < N) :
    |Passage.avg (2*N) f - Passage.avg N f| ≤
      (B+1 : ℝ) * 2^t / N + 2 * (1 - (count (BalancedMerger t 2) (2^t) : ℝ) / 2^t) := by
  let e := fun n => |f n + f (n+1) - 2 * f (shortcut n)| / 2
  have he (n : ℕ) : e n ∈ Set.Icc (0:ℝ) 1 := by
    unfold e
    refine ⟨by positivity, (div_le_one (by norm_num : (0:ℝ) < 2)).mpr ?_⟩
    obtain ⟨h₁,h₂⟩ := hf.bound n
    obtain ⟨h₃,h₄⟩ := hf.bound (n+1)
    obtain ⟨h₅,h₆⟩ := hf.bound (shortcut n)
    rw [abs_le]
    constructor <;> linarith
  have hz (n : ℕ) (hn : B * 2^t ≤ n) (hu : BalancedMerger t 2 n) : e n = 0 := by
    have hn' := (Nat.le_mul_of_pos_right B (Nat.two_pow_pos t)).trans hn
    have h : f (n+1) = f n := by
      rw [← hf.iterate t (n+1) (by omega), (hu 1 (by decide)).2, hf.iterate t n hn]
    unfold e
    rw [h, hf.step n hn', ← two_mul, sub_self, abs_zero, zero_div]
  have hs : |(∑ i ∈ range (2*N), f i) - 2 * ∑ n ∈ range N, f n| ≤
      2 * ∑ i ∈ range (2*N), e i := by
    rw [paired N f, paired N e, mul_sum, ← sum_sub_distrib, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ => ?_)
    have h : |f (2*n) + f (2*n+1) - 2 * f n| = 2 * e (2*n) := by
      unfold e
      rw [shortcut_even, mul_div_cancel₀ _ (by norm_num)]
    rw [h]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (he _).1) (by norm_num)
  have hpos : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have hsum := sum_merger_error B t 2 (2*N) e he hz
  rw [Nat.cast_mul, Nat.cast_ofNat] at hsum
  rw [Passage.avg, Passage.avg, Nat.cast_mul, Nat.cast_ofNat,
    ← mul_div_mul_left (∑ i ∈ range N, f i) (N:ℝ) (by norm_num : (2:ℝ) ≠ 0), ← sub_div, abs_div,
    abs_of_pos (by positivity : (0:ℝ) < 2*N)]
  apply (div_le_iff₀ (by positivity : (0:ℝ) < 2*N)).mpr
  refine hs.trans ((mul_le_mul_of_nonneg_left hsum (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_)
  field_simp

/-- Doubling becomes invisible to the average, uniformly over all
labels with the same exceptional threshold. -/
theorem double_flat (B : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ f : ℕ → ℝ, Label B f →
      |Passage.avg (2*N) f - Passage.avg N f| ≤ ε := by
  obtain ⟨C, hC, ht⟩ := balancedMerger_tail
  obtain ⟨m, hm⟩ := exists_nat_gt (8*C / ε)
  have hmp : (0:ℝ) < m := lt_trans (by positivity) hm
  let t := m^2
  have hs : Real.sqrt t = (m : ℝ) := by
    unfold t
    rw [Nat.cast_pow, Real.sqrt_sq hmp.le]
  have hu : 2 * (1 - (count (BalancedMerger t 2) (2^t) : ℝ) / 2^t) ≤ ε/2 := by
    have hh := ht t 2
    rw [hs, Nat.log2_two, Nat.cast_one] at hh
    apply le_of_mul_le_mul_left _ hmp
    linarith only [hh, (div_lt_iff₀ he).mp hm]
  obtain ⟨N₀, h₀⟩ := exists_nat_gt (2 * ((B+1 : ℝ) * 2^t) / ε)
  refine ⟨N₀, ?_⟩
  intro N hN f hf
  have h₁ := h₀.trans_le (Nat.cast_le.mpr hN)
  have hp : (0:ℝ) < N := lt_trans (by positivity) h₁
  have hl : (B+1 : ℝ) * 2^t / N ≤ ε/2 := by
    apply (div_le_iff₀ hp).mpr
    linarith only [(div_lt_iff₀ he).mp h₁]
  exact (double_bound hf t N (Nat.cast_pos.mp hp)).trans ((add_le_add hl hu).trans_eq (by ring))

end Collatz.Mean
