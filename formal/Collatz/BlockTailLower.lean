import Collatz.BlockLifting
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Lower bound for the balanced merger tail

The lower comparison and the selection of the all-even and all-odd words
are due to lyapunov_weaver, *Conditional clocks and source couplings for
Collatz synchronization* (rStation 13, Theorem 10) and *Synchronization
of growing Collatz blocks and selected references* (rStation 124,
discussion following Theorem 1). Here the argument uses finite binary
trees, a quadratic estimate at a barrier, and exponential moments.
The count gap is signed, so a fair step adds opposite increments even
when the two counts change order.
-/

namespace Collatz
namespace Block

private noncomputable def gap (u v : Point) : ℝ := (v.1 : ℝ) - u.1

private theorem gap_step (u v : Point) :
    ∃ a : ℝ, |a| ≤ 1 ∧ gap (next u false) (next v false) = gap u v + a ∧
      gap (next u true) (next v true) = gap u v - a := by
  let e (w : Point) (b : Bool) := (w.2 + 3 ^ w.1 * b.toNat) % 2
  have h (w : Point) : (e w false : ℝ) + e w true = 1 := by
    have h₀ : e w false + e w true = 1 := by
      simp only [e, Bool.toNat_false, Bool.toNat_true, mul_zero, add_zero, mul_one]
      have := Pair.three_odd w.1
      omega
    exact_mod_cast h₀
  have hg (b : Bool) :
      gap (next u b) (next v b) = gap u v + (e v b : ℝ) - e u b := by
    simp only [gap, next, e, Nat.cast_add]
    ring
  refine ⟨(e v false : ℝ) - e u false, abs_le.mpr ?_, ?_, ?_⟩
  · have hn (w : Point) (b : Bool) : 0 ≤ (e w b : ℝ) := Nat.cast_nonneg _
    constructor <;> linarith [h u, h v, hn u false, hn v false, hn u true, hn v true]
  · rw [hg]
    ring
  · rw [hg]
    linarith [h u, h v]

/-- A fused pair has gap zero, hence squared distance H² from H.
One step increases the mean squared distance by at most one. -/
private theorem gap_quadratic (n : ℕ) (u v : Point) (H : ℝ) :
    H ^ 2 * (1 - apartMean n u v) ≤ (gap u v - H) ^ 2 + n := by
  induction n generalizing u v with
  | zero =>
    rw [apartMean_zero, apart]
    split
    · next h => simp [h, gap]
    · simpa using sq_nonneg (gap u v - H)
  | succ n ih =>
    obtain ⟨a, ha, hf, ht⟩ := gap_step u v
    have h₀ := ih (next u false) (next v false)
    have h₁ := ih (next u true) (next v true)
    rw [hf] at h₀
    rw [ht] at h₁
    rw [apartMean_succ, Nat.cast_succ]
    linarith only [h₀, h₁, (sq_le_one_iff_abs_le_one a).mpr ha]

/-- Up to the barrier H the linear bound propagates by averaging. At H
the quadratic estimate guarantees survival with probability at least 3/4. -/
private theorem gap_linear (H : ℕ) (hH : 0 < H) (n : ℕ)
    (hn : 4 * (n : ℝ) ≤ (H : ℝ) ^ 2) (u v : Point) (hg : gap u v ≤ H) :
    3 * gap u v ≤ 4 * (H : ℝ) * apartMean n u v := by
  induction n generalizing u v with
  | zero =>
    rw [apartMean_zero, apart]
    split
    · next h => simp [h, gap]
    · linarith [Nat.cast_nonneg (α := ℝ) H]
  | succ n ih =>
    rcases hg.eq_or_lt with he | hl
    · have hq := gap_quadratic (n + 1) u v H
      rw [he, sub_self, zero_pow (by decide : 2 ≠ 0)] at hq
      apply le_of_mul_le_mul_left _ (show 0 < (H : ℝ) by positivity)
      rw [he]
      linarith only [hn, hq]
    · have hc : v.1 < H + u.1 := by exact_mod_cast sub_lt_iff_lt_add.mp hl
      have hd : (v.1 : ℝ) + 1 ≤ H + (u.1 : ℝ) := by exact_mod_cast hc
      have hj : gap u v + 1 ≤ (H : ℝ) := by unfold gap; linarith only [hd]
      obtain ⟨a, ha, hf, ht⟩ := gap_step u v
      have hn' : 4 * (n : ℝ) ≤ (H : ℝ) ^ 2 := by push_cast at hn; linarith
      have h₀ := ih hn' (next u false) (next v false) (by rw [hf]; linarith [(abs_le.mp ha).2])
      have h₁ := ih hn' (next u true) (next v true) (by rw [ht]; linarith [(abs_le.mp ha).1])
      rw [hf] at h₀
      rw [ht] at h₁
      rw [apartMean_succ]
      linarith only [h₀, h₁]

private theorem gap_exp (n : ℕ) (u v : Point) (θ : ℝ) :
    1 - apartMean n u v ≤ Real.exp (n * θ ^ 2 / 2 - θ * gap u v) := by
  induction n generalizing u v with
  | zero =>
    rw [apartMean_zero, apart]
    split
    · next h => simp [h, gap]
    · rw [sub_self]; exact (Real.exp_pos _).le
  | succ n ih =>
    obtain ⟨a, ha, hf, ht⟩ := gap_step u v
    have h₀ := ih (next u false) (next v false)
    have h₁ := ih (next u true) (next v true)
    rw [hf] at h₀
    rw [ht] at h₁
    let x := (n : ℝ) * θ ^ 2 / 2 - θ * gap u v
    have hc : Real.cosh (θ * a) ≤ Real.exp (θ ^ 2 / 2) := by
      apply (Real.cosh_le_exp_half_sq _).trans
      rw [Real.exp_le_exp, mul_pow]
      nlinarith [mul_le_of_le_one_right (sq_nonneg θ) ((sq_le_one_iff_abs_le_one a).mpr ha)]
    rw [apartMean_succ, Nat.cast_succ]
    calc
      _ ≤ (Real.exp (x - θ * a) + Real.exp (x + θ * a)) / 2 := by
        rw [show x - θ * a = n * θ ^ 2 / 2 - θ * (gap u v + a) by unfold x; ring,
            show x + θ * a = n * θ ^ 2 / 2 - θ * (gap u v - a) by unfold x; ring]
        linarith only [h₀, h₁]
      _ = Real.exp x * Real.cosh (θ * a) := by
        rw [Real.cosh_eq, sub_eq_add_neg, Real.exp_add, Real.exp_add]
        ring
      _ ≤ Real.exp x * Real.exp (θ ^ 2 / 2) := mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; unfold x; ring

private theorem extremes (D k t : ℕ) (hd : 2 ^ k ≤ D) (ht : t < 2 ^ k) :
    ∃ u ∈ liftFamily k t (initial D 1), ∃ v ∈ liftFamily k t (initial D 1),
      gap u v = k := by
  have cover (r : Fin (2 ^ k)) :
      ∃ w ∈ liftFamily k t (initial D 1), w.1 = oddInputs k r.val := by
    have hr := r.isLt
    obtain ⟨i, hi, he⟩ : ∃ i < D, oddInputs k (1 + i + t) = oddInputs k r.val := by
      by_cases h : 1 + t ≤ r.val
      · refine ⟨r.val - (1 + t), by omega, ?_⟩
        rw [show 1 + (r.val - (1 + t)) + t = r.val by omega]
      · refine ⟨r.val + 2 ^ k - (1 + t), by omega, ?_⟩
        rw [show 1 + (r.val + 2 ^ k - (1 + t)) + t = r.val + 2 ^ k * 1 by omega,
          oddInputs_lift]
    refine ⟨liftPoint k t (0, 1 + i),
      Finset.mem_image.mpr ⟨(0, 1 + i),
        Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩, rfl⟩, ?_⟩
    simpa [liftPoint] using he
  obtain ⟨r, hr⟩ := (parityWord_bijective k).2 (fun _ => 0)
  obtain ⟨s, hs⟩ := (parityWord_bijective k).2 (fun _ => 1)
  obtain ⟨u, hu, heu⟩ := cover r
  obtain ⟨v, hv, hev⟩ := cover s
  refine ⟨u, hu, v, hv, ?_⟩
  change parityWord k r.val = _ at hr
  change parityWord k s.val = _ at hs
  simp [gap, heu, hev, oddInputs_eq_sum_parityWord, hr, hs]

private theorem apart_le_failure (n : ℕ) (S : Family) (u v : Point) (hu : u ∈ S) (hv : v ∈ S) :
    apartMean n u v ≤ 1 - fair advance n fused S := by
  induction n generalizing u v S with
  | zero =>
    rw [apartMean_zero, apart, fair_zero, fused]
    by_cases h : S.card ≤ 1
    · simp [h, Finset.card_le_one.mp h u hu v hv]
    · rw [ite_eq_right h]; split <;> norm_num
  | succ n ih =>
    have h (b : Bool) := ih (advance S b) (next u b) (next v b)
      (mem_advance.mpr ⟨u, hu, rfl⟩) (mem_advance.mpr ⟨v, hv, rfl⟩)
    rw [apartMean_succ, fair_succ]
    linarith only [h false, h true]

/-- Choose the two extreme words after seeing k bits, before averaging
over the remaining n bits. -/
private theorem prefix_comparison {D k n : ℕ} (hd : 2 ^ k ≤ D) {A : ℝ}
    (ha : ∀ u v, gap u v = k → A ≤ apartMean n u v) :
    A ≤ 1 - fair advance (k + n) fused (initial D 1) := by
  rw [fair_add, ← fair_const advance k 1 (initial D 1), ← fair_sub_fun,
    ← fair_const advance k A (initial D 1), fair_advance_eq_sum, fair_advance_eq_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro t ht
  obtain ⟨u, hu, v, hv, he⟩ := extremes D k t hd (Finset.mem_range.mp ht)
  exact (ha _ _ he).trans (apart_le_failure n _ u v hu hv)

private theorem success_le_one (N D : ℕ) : fair advance N fused (initial D 1) ≤ 1 := by
  apply fair_le
  intro S
  rw [fused]
  split <;> norm_num

end Block

open Block

/-- A uniform matching lower bound for the failure probability. The
square-root form covers time zero and empty or singleton blocks. -/
theorem balancedMerger_tail_lower (N D : ℕ) :
    min (Real.sqrt N) (D.log2 : ℝ) ≤
      4 * Real.sqrt N * (1 - (count (BalancedMerger N D) (2 ^ N) : ℝ) / 2 ^ N) := by
  rw [← fair_fused_initial_mul, mul_div_cancel_right₀ _ (by positivity)]
  have hf := sub_nonneg.mpr (success_le_one N D)
  by_cases hN : N = 0
  · subst N
    simp
  by_cases hD : D = 0
  · subst D
    apply min_le_of_right_le
    rw [Nat.log2_zero, Nat.cast_zero]
    exact mul_nonneg (by positivity) hf
  let H := ⌈2 * Real.sqrt N⌉₊
  let k := min (min D.log2 N) H
  have hs : 1 ≤ Real.sqrt N := Real.one_le_sqrt.mpr (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN)
  have hs₂ := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) N)
  have hl : 2 * Real.sqrt N ≤ H := Nat.le_ceil _
  have hu : (H : ℝ) ≤ 3 * Real.sqrt N := by
    have ht : (H : ℝ) < 2 * Real.sqrt N + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hH : 0 < (H : ℝ) := by linarith
  have hk : min (Real.sqrt N) (D.log2 : ℝ) ≤ k := by
    unfold k
    rw [Nat.cast_min, Nat.cast_min]
    exact le_min (le_min (min_le_right _ _) (min_le_of_left_le (by nlinarith)))
      (min_le_of_left_le (by linarith))
  have hkD : k ≤ D.log2 := (min_le_left _ H).trans (min_le_left _ _)
  have hkN : k ≤ N := (min_le_left _ H).trans (min_le_right _ _)
  have hn : 4 * ((N - k : ℕ) : ℝ) ≤ (H : ℝ) ^ 2 := by
    have h : ((N - k : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N k
    nlinarith [Real.sqrt_nonneg (N : ℝ)]
  have h := prefix_comparison (n := N - k) (A := 3 * (k : ℝ) / (4 * H))
    ((Nat.le_log2 hD).mp hkD) (by
      intro u v he
      apply (div_le_iff₀ (by positivity)).mpr
      rw [mul_comm (apartMean _ _ _), ← he]
      apply gap_linear H (by exact_mod_cast hH) _ hn
      rw [he]
      exact_mod_cast (show k ≤ H from min_le_right _ _))
  rw [Nat.add_sub_of_le hkN] at h
  have hc := (div_le_iff₀ (by positivity : 0 < 4 * (H : ℝ))).mp h
  linarith only [hk, hc, mul_le_mul_of_nonneg_right hu hf]

/-- At k = min(⌊log₂ D⌋,N), the probability of fusion times k²
is at most N−k. In particular fusion is impossible if D ≥ 2^N and N > 0. -/
theorem balancedMerger_quadratic (N D : ℕ) :
    let k := min D.log2 N
    (k : ℝ) ^ 2 * ((count (BalancedMerger N D) (2 ^ N) : ℝ) / 2 ^ N) ≤ ((N - k : ℕ) : ℝ) := by
  intro k
  rw [← fair_fused_initial_mul, mul_div_cancel_right₀ _ (by positivity)]
  by_cases hk : k = 0
  · rw [hk]; simp
  have hD : D ≠ 0 := by
    rintro rfl
    exact hk (by simp [k])
  have hkN : k ≤ N := min_le_right _ _
  have hpos : 0 < (k : ℝ) ^ 2 := by positivity
  have h := prefix_comparison (k := k) (n := N - k)
    (A := 1 - ((N - k : ℕ) : ℝ) / (k : ℝ) ^ 2)
    ((Nat.le_log2 hD).mp (min_le_left _ _)) (by
      intro u v he
      have hq := gap_quadratic (N - k) u v k
      rw [he, sub_self, zero_pow (by decide : 2 ≠ 0), zero_add, mul_comm] at hq
      linarith only [(le_div_iff₀ hpos).mpr hq])
  rw [Nat.add_sub_of_le hkN] at h
  rw [mul_comm]
  apply (le_div_iff₀ hpos).mp
  linarith only [h]

/-- Exponential saving in the supercritical regime. At positive times
with D ≥ 2^N the quadratic bound gives the stronger exact zero. -/
theorem balancedMerger_exp (N D : ℕ) (hN : D.log2 < N) :
    (count (BalancedMerger N D) (2 ^ N) : ℝ) / 2 ^ N ≤
      Real.exp (-((D.log2 : ℝ) ^ 2) / (2 * ((N - D.log2 : ℕ) : ℝ))) := by
  rw [← fair_fused_initial_mul, mul_div_cancel_right₀ _ (by positivity)]
  by_cases hD : D = 0
  · subst D
    simpa using success_le_one N 0
  let k := D.log2
  let n := N - k
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hN
  have h := prefix_comparison (k := k) (n := n)
    (A := 1 - Real.exp (-((k : ℝ) ^ 2) / (2 * n)))
    ((Nat.le_log2 hD).mp le_rfl) (by
      intro u v he
      have hq := gap_exp n u v ((k : ℝ) / n)
      rw [he, show n * ((k : ℝ) / n) ^ 2 / 2 - ((k : ℝ) / n) * k =
        -((k : ℝ) ^ 2) / (2 * n) by field_simp; ring] at hq
      linarith only [hq])
  rw [show k + n = N from Nat.add_sub_of_le hN.le] at h
  linarith only [h]

end Collatz
