import Collatz.PassageApplication
import Collatz.MeanCoverage
import Collatz.Predecessors

/-!
# An ordinary deadline with a reserve for all bounded states
-/

namespace Collatz.Deadline

open Finset Filter Topology Collatz.Mean
open scoped Classical

/-- At most 209 ordinary steps per bit of the upper endpoint. -/
def time (X : ℕ) : ℕ := 209 * (X.log2 + 1)

/-- A visit to a prescribed ordinary target by step k, counting time zero. -/
def By (k t n : ℕ) : Prop := ∃ i ≤ k, collatz^[i] n = t

def Late (k t n : ℕ) : Prop := ReachesTarget t n ∧ ¬ By k t n

theorem exact_time (j n : ℕ) :
    collatz^[j + oddInputs j n] n = shortcut^[j] n := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih =>
    rw [oddInputs, Function.iterate_succ_apply shortcut]
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · rw [h, Nat.add_zero, Nat.succ_add, Function.iterate_succ_apply]
      rw [show collatz n = shortcut n by simp [collatz, shortcut, h]]
      exact ih _
    · rw [h, show j.succ + (oddInputs j (shortcut n) + 1) =
        (j + oddInputs j (shortcut n)) + 1 + 1 by omega,
        Function.iterate_succ_apply, Function.iterate_succ_apply,
        ← shortcut_eq_two_steps (by omega : n % 2 ≠ 0)]
      exact ih _

/-- A nonincreasing prefix has at most 12 odd steps per 19 steps. -/
theorem odd_cost {n i : ℕ} (hn : 0 < n) (hi : shortcut^[i] n ≤ n) :
    19 * oddInputs i n ≤ 12 * i := by
  have h : 3^(oddInputs i n) ≤ 2^i := by
    exact Nat.le_of_mul_le_mul_right ((Digit.homogeneous_le i n).trans
      (Nat.mul_le_mul_left _ hi)) hn
  have hp : 2^(19 * oddInputs i n) ≤ 2^(12*i) := by
    rw [pow_mul, mul_comm 12, pow_mul]
    apply (Nat.pow_le_pow_left (by decide : 2^19 ≤ 3^12) _).trans
    rw [← pow_mul, mul_comm, pow_mul]
    exact Nat.pow_le_pow_left h _
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hp

theorem barrier_time {n B i x : ℕ} (hn : 0 < n)
    (ht : i ≤ 128*x) (hi : shortcut^[i] n ≤ B) :
    ∃ j, 19*j ≤ 3968*x ∧ collatz^[j] n ≤ B := by
  by_cases h : n ≤ B
  · exact ⟨0, by omega, h⟩
  have hq := odd_cost hn (hi.trans (Nat.le_of_not_ge h))
  exact ⟨i + oddInputs i n, by omega, by rw [exact_time]; exact hi⟩

theorem By.mono {k j t n : ℕ} (h : By k t n) (hj : k ≤ j) : By j t n := by
  obtain ⟨i, hi, he⟩ := h
  exact ⟨i, hi.trans hj, he⟩

/-- Existence of a common cap for the finite visits from a bounded square.
No decision procedure for infinite orbits enters this assertion. -/
theorem finite_cap (B Z : ℕ) :
    ∃ M, ∀ n ≤ B, ∀ z ≤ Z, ReachesTarget z n → By M z n := by
  classical
  let f (p : ℕ × ℕ) :=
    if h : ReachesTarget p.2 p.1 then Nat.find h else 0
  let A := (range (B+1)) ×ˢ (range (Z+1))
  refine ⟨A.sup f, ?_⟩
  intro n hn z hz h
  have hm : (n,z) ∈ A := mem_product.mpr
    ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩
  refine ⟨f (n,z), le_sup hm, ?_⟩
  simp only [f, dite_eq_left h]
  exact Nat.find_spec h

theorem split_visit {n j z : ℕ} (h : ReachesTarget z n) :
    By j z n ∨ ReachesTarget z (collatz^[j] n) := by
  obtain ⟨i, hi⟩ := h
  rcases le_total i j with hij | hij
  · exact Or.inl ⟨i,hij,hi⟩
  · exact Or.inr ⟨i-j, by rw [← Function.iterate_add_apply, Nat.sub_add_cancel hij, hi]⟩

/-- Beyond a rank depending only on the two finite cutoffs, any late
eventual hit of one of the targets requires avoiding the entire barrier. -/
theorem late_avoids (R Z : ℕ) :
    ∃ N, ∀ X ≥ N, ∀ n ≥ 1, (∃ z ≤ Z, Late (time X) z n) →
      Descent.Avoids R (128*(X.log2+1)) n := by
  obtain ⟨M, hM⟩ := finite_cap (2^R) Z
  refine ⟨2^(19*M), ?_⟩
  rintro X hX n hn ⟨z,hz,hi,hl⟩ i htime
  have hx : 19*M ≤ X.log2 :=
    (Nat.le_log2 ((Nat.two_pow_pos _).trans_le hX).ne').mpr hX
  by_contra! hb
  obtain ⟨j,hj,hh⟩ := barrier_time hn htime hb
  have ht : M+j ≤ time X := by unfold time; omega
  apply hl
  rcases split_visit (j := j) hi with h | h
  · exact h.mono (by omega)
  obtain ⟨l,hle,he⟩ := hM _ hh _ hz h
  exact ⟨l+j, by omega, by rw [Function.iterate_add_apply, he]⟩

theorem late_estimate (r : ℝ) (hr : 9659067/10000000 < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ R Z : ℕ, ∃ N, ∀ X ≥ N,
      (count (fun n => ∃ z ≤ Z, Late (time X) z n) X : ℝ) ≤ K * X * r^R := by
  obtain ⟨K,hK,h⟩ := Passage.uniform_avoidance r hr
  refine ⟨K,hK,?_⟩
  intro R Z
  obtain ⟨N,hN⟩ := late_avoids R Z
  refine ⟨N, ?_⟩
  intro X hX
  refine le_trans (b := (((Icc 1 X).filter
    (Descent.Avoids R (128*(X.log2+1)))).card : ℝ)) ?_ (h _ _)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro n hn
  obtain ⟨hl,hu,he⟩ := mem_anchors.mp hn
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hl,hu⟩, hN X hX n hl he⟩

/-- The whole collection of visits to a bounded set of targets is
captured by the deadline outside a set of asymptotic density zero. -/
theorem late_zero (Z : ℕ) :
    Tendsto (fun X => (count (fun n => ∃ z ≤ Z, Late (time X) z n) X : ℝ) / X)
      atTop (𝓝 0) := by
  obtain ⟨K,hK,h⟩ := late_estimate (97/100) (by norm_num)
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  obtain ⟨R,hR⟩ := exists_pow_lt_of_lt_one (div_pos he hK) (by norm_num : (97/100:ℝ) < 1)
  obtain ⟨N,hN⟩ := h R Z
  filter_upwards [eventually_ge_atTop (N+1)] with X hX
  have hp : (0:ℝ) < X := Nat.cast_pos.mpr (by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hp]
  rw [lt_div_iff₀ hK] at hR
  apply lt_of_le_of_lt (hN X (by omega))
  rw [mul_comm _ ((97/100 : ℝ)^R), ← mul_assoc]
  exact mul_lt_mul_of_pos_right hR hp

theorem fixed_late (z : ℕ) :
    Tendsto (fun X => (count (Late (time X) z) X : ℝ) / X) atTop (𝓝 0) := by
  apply squeeze_zero (fun _ => by positivity) _ (late_zero z)
  intro X
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg X)
  apply Nat.cast_le.mpr
  exact count_mono (fun _ _ _ hn => ⟨z,le_rfl,hn⟩)

/-- Conversion of eventual density into a finite hitting-time test. -/
theorem hits_of_late {t : ℕ} {l : ℝ} {k : ℕ → ℕ}
    (h : HasDensity (ReachesTarget t) l)
    (hk : Tendsto (fun X => (count (Late (k X) t) X : ℝ) / X) atTop (𝓝 0)) :
    Tendsto (fun X => (count (By (k X) t) X : ℝ) / X) atTop (𝓝 l) := by
  unfold HasDensity at h
  have hl := h.sub hk
  rw [sub_zero] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hl h
  · intro X
    have hi := calc
      count (ReachesTarget t) X
          ≤ count (fun n => By (k X) t n ∨ Late (k X) t n) X :=
        count_mono (fun n _ _ he => or_iff_not_imp_left.mpr fun h' => ⟨he,h'⟩)
      _ ≤ _ := count_or_le _ _ _
    change (_:ℝ)/X - (_:ℝ)/X ≤ _
    rw [← sub_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg X)
    rw [sub_le_iff_le_add]
    exact_mod_cast hi
  · intro X
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg X)
    apply Nat.cast_le.mpr
    apply count_mono
    rintro n _ _ ⟨i,_,he⟩
    exact ⟨i,he⟩

theorem visits (t : ℕ) : ∃ h : ℝ, h ∈ Set.Icc (0:ℝ) 1 ∧
    HasDensity (ReachesTarget t) h ∧
    Tendsto (fun X => (count (By (time X) t) X : ℝ) / X) atTop (𝓝 h) := by
  obtain ⟨h,hI,ht⟩ := target_density t
  exact ⟨h,hI,ht,hits_of_late ht (fixed_late t)⟩

/-- For a visit to the barrier itself no reserve is necessary. -/
noncomputable def stalled (B X : ℕ) : Finset ℕ :=
  (Icc 1 X).filter fun n => ∀ j, 19*j ≤ 3968*(X.log2+1) → B < collatz^[j] n

theorem barrier_power (a : ℝ) (ha : 0 < a)
    (hr : (9659067/10000000:ℝ) * (2:ℝ)^a < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ B > 0, ∀ X : ℕ, (stalled B X).card * (B:ℝ)^a ≤ K * X := by
  refine Passage.power_of_subset _ ?_ a ha hr
  intro B X R hb n hn
  obtain ⟨hx,hs⟩ := mem_filter.mp hn
  refine mem_filter.mpr ⟨hx, fun i hi => ?_⟩
  by_contra! h
  obtain ⟨j,hj,he⟩ := barrier_time (mem_Icc.mp hx).1 hi (h.trans hb)
  exact (hs j hj).not_ge he

theorem barrier_explicit :
    ∃ K : ℝ, 0 < K ∧ ∀ B > 0, ∀ X : ℕ,
      (stalled B X).card * (B:ℝ)^(9/200:ℝ) ≤ K * X := by
  apply barrier_power _ (by norm_num)
  apply lt_of_pow_lt_pow_left₀ 200 (by norm_num)
  rw [mul_pow, ← Real.rpow_natCast ((2:ℝ)^(9/200:ℝ)), ← Real.rpow_mul (by norm_num)]
  norm_num

/-- Exponent 0.050044 with the sharper ordinary-time cutoff. -/
theorem barrier_adaptive :
    ∃ K : ℝ, 0 < K ∧ ∀ B > 0, ∀ X : ℕ,
      (stalled B X).card * (B:ℝ)^(12511/250000:ℝ) ≤ K * X :=
  barrier_power _ (by norm_num) Adaptive.gain

end Collatz.Deadline
