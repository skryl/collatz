import Collatz.ClockDeadline
import Collatz.DecideBudget

/-!
# The dyadic odd-budget gap criterion
-/

namespace Collatz.Clock

open Finset Filter Topology Collatz.Passage
open scoped Classical


open Collatz.Deadline Collatz.Mean

theorem dyadic_rank (L : ℕ) : (2^L:ℕ).log2 = L :=
  (Nat.log2_eq_iff (Nat.two_pow_pos L).ne').mpr ⟨le_rfl,
    Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self L)⟩

theorem dyadic_width (L : ℕ) : width (2^L) = 2^Nat.sqrt L := by
  rw [width, dyadic_rank]

theorem odd_ratio (p : ℕ) :
    Tendsto (fun X : ℕ => ((p * X.log2 : ℕ) : ℝ) / bits X) atTop (𝓝 p) := by
  have h₀ : Tendsto (fun X => (p:ℝ)/(bits X:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp bits_atTop)
  have hl := (tendsto_const_nhds (x := (p:ℝ))).sub h₀
  rw [sub_zero] at hl
  apply hl.congr
  intro X
  have hx : 0 < (bits X:ℝ) := Nat.cast_pos.mpr (bits_pos X)
  rw [Nat.cast_mul]
  field_simp
  unfold bits
  push_cast
  ring

/-- If Collatz is true, on every large enough sample almost every
anchor alone already succeeds under this odd-input deadline. -/
theorem budget_bound (hc : Conjecture) {k : ℕ → ℕ}
    (hk : Tendsto (cutoff 0 1 k) atTop atTop) (d : ℕ) :
    ∃ N, ∀ X ≥ N, ∀ D ≥ 1, d * budgetMissCount (k X) D X < X := by
  obtain ⟨h,_,_,he,_,_,_,hl⟩ := clocks
  have hs := hl.late _ hk
  rw [he.mpr hc] at hs
  have ht := (tendsto_const_nhds (x := (1:ℝ))).sub hs
  rw [sub_self] at ht
  have hu := ht.const_mul (d:ℝ)
  rw [mul_zero] at hu
  apply eventually_atTop.mp
  filter_upwards [hu.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)),
    eventually_ge_atTop (1:ℕ)] with X hX hp
  intro D hd
  have hc' : budgetMissCount (k X) D X ≤ count (fun n => ¬ Budget (k X) n) X := by
    rw [budgetMissCount_eq_count]
    exact count_mono (fun _ _ _ h => by simpa using h 0 hd)
  have hx : 0 < (X:ℝ) := Nat.cast_pos.mpr hp
  have heq : 1 - fraction Budget k X = (count (fun n => ¬ Budget (k X) n) X : ℝ)/X := by
    unfold fraction
    rw [sub_eq_iff_eq_add', ← add_div, ← Nat.cast_add, count_complement, div_self hx.ne']
  change (d:ℝ) * (1 - fraction Budget k X) < 1 at hX
  rw [heq, ← mul_div_assoc, div_lt_iff₀ hx, one_mul] at hX
  exact lt_of_le_of_lt (Nat.mul_le_mul_left d hc') (by exact_mod_cast hX)

theorem dyadic_test {k : ℕ → ℕ} (hk : Tendsto (cutoff 0 1 k) atTop atTop) :
    (∀ d N : ℕ, ∃ L ≥ N, d * budgetMissCount (k (2^L)) (2^Nat.sqrt L) (2^L) < 2^L) ↔
      Conjecture := by
  constructor
  · intro h
    apply conjecture_of_critical_windows (by norm_num : (0:ℝ) < 1)
    intro d N
    obtain ⟨L,hL,hb⟩ := h d N
    have hc : count (Misses (criticalWidth 1 (2^L))) (2^L) ≤
        count (Misses (2^Nat.sqrt L)) (2^L) := by
      rw [← dyadic_width]
      exact count_mono fun n _ _ hm i hi => hm i (hi.trans_le (width_le _))
    exact ⟨2^L,hL.trans Nat.lt_two_pow_self.le, lt_of_le_of_lt
      (Nat.mul_le_mul_left _ (hc.trans (misses_le_budgetMissCount _ _ _))) hb⟩
  intro h d N
  obtain ⟨N₀,h₀⟩ := budget_bound h hk d
  exact ⟨N+N₀, by omega, h₀ _ ((Nat.le_add_left _ N).trans
    Nat.lt_two_pow_self.le) _ (Nat.two_pow_pos _)⟩

/-- The exact power-of-two samples and odd budget of the initial plan. -/
theorem dyadic_three_iff :
    (∀ d N : ℕ, ∃ L ≥ N,
      d * budgetMissCount (3*L) (2^Nat.sqrt L) (2^L) < 2^L) ↔ Conjecture := by
  have hk := threshold_atTop (fun X => 3 * X.log2)
    (c := rate 0 1) (by simpa using rate_lt_three : rate 0 1 < ((3:ℕ):ℝ)) (odd_ratio 3)
  simpa only [dyadic_rank] using dyadic_test hk

/-- A smaller integer budget above the same transition. -/
theorem dyadic_241_iff :
    (∀ d N : ℕ, ∃ L ≥ N,
      d * budgetMissCount (241*(L+1)/100) (2^Nat.sqrt L) (2^L) < 2^L) ↔ Conjecture := by
  have hk := threshold_atTop (hundredths 241) (c := rate 0 1)
    (by exact_mod_cast rate_upper.2.2 : rate 0 1 < (241:ℕ)/(100:ℝ)) (ratio_hundredths 241)
  simpa only [hundredths, bits, dyadic_rank] using dyadic_test hk

noncomputable def dyadicGaps (k L : ℕ) : ℕ :=
  let D := 2^Nat.sqrt L
  gapSum D 0 (2^L+D) (anchors (Budget k) (2^L+D-1)).sort

theorem dyadicGaps_eq (k L : ℕ) :
    dyadicGaps k L = budgetMissCount k (2^Nat.sqrt L) (2^L) := by
  rw [budgetMissCount_eq_count, count_avoids_eq_gapSum _ _ _ (Nat.two_pow_pos _)]
  rfl

theorem dyadic_gaps_iff :
    (∀ d N : ℕ, ∃ L ≥ N, d * dyadicGaps (3*L) L < 2^L) ↔ Conjecture := by
  simp only [dyadicGaps_eq]
  exact dyadic_three_iff

theorem all_dyadic_gaps_iff :
    (∀ d : ℕ, ∃ N, ∀ L ≥ N, d * dyadicGaps (3*L) L < 2^L) ↔ Conjecture := by
  constructor
  · intro h
    apply dyadic_gaps_iff.mp
    intro d N
    obtain ⟨M,hM⟩ := h d
    exact ⟨N+M, by omega, hM _ (by omega)⟩
  intro hc d
  have hk := threshold_atTop (fun X => 3 * X.log2)
    (c := rate 0 1) (by simpa using rate_lt_three : rate 0 1 < ((3:ℕ):ℝ)) (odd_ratio 3)
  obtain ⟨N,hN⟩ := budget_bound hc hk d
  refine ⟨N,?_⟩
  intro L hL
  rw [dyadicGaps_eq]
  simpa only [dyadic_rank] using hN (2^L) (hL.trans Nat.lt_two_pow_self.le)
    (2^Nat.sqrt L) (Nat.two_pow_pos _)

end Collatz.Clock
