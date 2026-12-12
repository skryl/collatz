import Collatz.ClockVisits
import Collatz.TracePacking
import Collatz.TraceSum
import Collatz.DigitParity
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Ordering two clocks before the first visit

On any simple shortcut segment the real multiplicative correction
is bounded by an absolute constant. The part of a binary octave with
sufficiently many steps remaining is packed by distinct images.
Everything else can be summed geometrically in the remaining time.
Thus on a fixed multiplicative interval the shortcut and ordinary
first visits cannot be oppositely ordered by more than a fixed number
of shortcut steps.
-/

namespace Collatz.Phase

open Finset Function Clock

private theorem prefix_packed {x L : ℕ}
    (hi : Set.InjOn (fun i : ℕ => shortcut^[i] x) {i : ℕ | i < L})
    (S : Finset ℕ)
    (hr : ∀ i ∈ S, shortcut^[i] x < 2^(L-i)) :
    Trace.Packed (S.image (fun i => shortcut^[i] x)) := by
  intro n _ A ha ho
  refine Trace.octave_pack_strong n A ho ?_
  intro u hu v hv he
  have hx := (ho u hu).1
  have hy := (ho v hv).1
  obtain ⟨i,hi',rfl⟩ := mem_image.mp (ha hu)
  obtain ⟨j,hj',rfl⟩ := mem_image.mp (ha hv)
  have hlt (i : ℕ) (h : i ∈ S) (hn : 2^n ≤ shortcut^[i] x) : n+i < L := by
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hn.trans_lt (hr i h))
    omega
  rw [← iterate_add_apply, ← iterate_add_apply] at he
  have : i = j := Nat.add_left_cancel (hi (hlt i hi' hx) (hlt j hj' hy) he)
  rw [this]

private theorem geometric_sum (L : ℕ) :
    ∑ i ∈ range L, (1:ℝ)/2^(L-i) ≤ 1 := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ, show L+1-L=1 by omega]
    have hh : ∑ i ∈ range L, (1:ℝ)/2^(L+1-i) =
        (∑ i ∈ range L, (1:ℝ)/2^(L-i))/2 := by
      rw [sum_div]
      apply sum_congr rfl
      intro i hi
      rw [show L+1-i = (L-i)+1 by have := mem_range.mp hi; omega, pow_succ]
      ring
    rw [hh]
    rw [pow_one]
    linarith

/-- Reciprocal sum on every simple segment, with an explicit constant. -/
theorem reciprocal_prefix (x L : ℕ)
    (hi : Set.InjOn (fun i : ℕ => shortcut^[i] x) {i : ℕ | i < L}) :
    ∑ i ∈ range L, (1:ℝ)/shortcut^[i] x ≤ 152 := by
  let f (i : ℕ) := shortcut^[i] x
  let S := (range L).filter (fun i => 2 ≤ f i ∧ f i < 2^(L-i))
  have hh : Trace.Packed (S.image f) := prefix_packed hi S
    (fun _ h => (mem_filter.mp h).2.2)
  have hp : ∀ y ∈ S.image f, 2^1 ≤ y := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp hi).2.1
  have hs := Trace.reciprocal_sum hh 1 (by decide) hp
  rw [sum_image (fun i hi' j hj' => hi (mem_range.mp (mem_filter.mp hi').1)
    (mem_range.mp (mem_filter.mp hj').1))] at hs
  have hs' : ∑ i ∈ range L, (if 2 ≤ f i ∧ f i < 2^(L-i) then (1:ℝ)/f i else 0) ≤
      150 * (49/50:ℝ)^1 := by
    rw [← sum_filter]
    exact hs
  have ho : (∑ i ∈ range L, if f i = 1 then (1:ℝ) else 0) ≤ 1 := by
    by_cases h : ∃ i ∈ range L, f i = 1
    · obtain ⟨i,hi',he⟩ := h
      rw [sum_eq_single_of_mem i hi', ite_eq_left he]
      · intro j hj' hj
        exact ite_eq_right (fun he' => hj (hi (mem_range.mp hj') (mem_range.mp hi') (he'.trans he.symm)))
    · push Not at h
      apply le_trans (b := ∑ _i ∈ range L, (0:ℝ))
      · exact sum_le_sum fun i hi' => le_of_eq (ite_eq_right (h i hi'))
      · simp
  refine le_trans ?_ ((add_le_add (add_le_add hs' ho) (geometric_sum L)).trans (by norm_num))
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  change 1/(f i : ℝ) ≤ _
  by_cases h : 2 ≤ f i ∧ f i < 2^(L-i)
  · rw [ite_eq_left h]
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by split <;> norm_num)) (by positivity)
  · rw [ite_eq_right h, zero_add]
    by_cases he : f i = 1
    · simp [he]
    rw [ite_eq_right he, zero_add]
    by_cases hz : f i = 0
    · simp [hz]
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast (show 2^(L-i) ≤ f i by omega)

private theorem step_exp {x : ℕ} (hx : 0 < x) :
    2 * (shortcut x : ℝ) ≤ 3^(x%2) * (x:ℝ) * Real.exp (1/x) := by
  have he : 2 * shortcut x = 3^(x%2)*x + x%2 := by
    unfold shortcut
    rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h] <;> omega
  have he' : 2 * (shortcut x : ℝ) = 3^(x%2)*(x:ℝ) + ((x%2:ℕ):ℝ) := by exact_mod_cast he
  rw [he']
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity))
  have hx' : (x:ℝ) ≠ 0 := by positivity
  rw [mul_add, mul_one, add_comm, mul_assoc _ (x:ℝ), mul_one_div_cancel hx']
  have h₁ : ((x%2:ℕ):ℝ) ≤ 1 := by exact_mod_cast (show x%2 ≤ 1 by omega)
  linarith only [h₁, one_le_pow₀ (n := x%2) (by norm_num : (1:ℝ) ≤ 3)]

private theorem exp_upper (x L : ℕ) (hx : 0 < x) :
    (2:ℝ)^L * (shortcut^[L] x : ℝ) ≤
      3^oddInputs L x * (x:ℝ) * Real.exp (∑ i ∈ range L, (1:ℝ)/shortcut^[i] x) := by
  induction L with
  | zero => simp [oddInputs]
  | succ L ih =>
    have hy : 0 < shortcut^[L] x := by
      clear ih
      induction L with
      | zero => exact hx
      | succ i h => rw [iterate_succ_apply']; exact shortcut_pos h
    have ho : oddInputs (L+1) x = oddInputs L x + shortcut^[L] x % 2 := by
      rw [oddInputs_add_steps]
      simp [oddInputs]
    rw [pow_succ, iterate_succ_apply', mul_assoc, ho, pow_add, sum_range_succ, Real.exp_add]
    apply le_trans (mul_le_mul_of_nonneg_left (step_exp hy) (by positivity))
    have ht := mul_le_mul_of_nonneg_right ih
      (show 0 ≤ (3:ℝ)^(shortcut^[L] x % 2) * Real.exp (1/shortcut^[L] x) by positivity)
    convert ht using 1 <;> ring

theorem first_inj {t x : ℕ} (hx : ReachesShortcut t x) :
    Set.InjOn (fun i : ℕ => shortcut^[i] x) {i : ℕ | i < shortcutVisit t x} := by
  have aux (i j : ℕ) (hj : j < shortcutVisit t x)
      (he : shortcut^[i] x = shortcut^[j] x) : j ≤ i := by
    have hh : shortcut^[shortcutVisit t x-j+i] x = t := by
      rw [iterate_add_apply, he, ← iterate_add_apply, Nat.sub_add_cancel hj.le,
        shortcutVisit_spec hx]
    have := ((shortcutVisit_le_iff t x _).mpr ⟨_,le_rfl,hh⟩).2
    omega
  exact fun i hi j hj he => le_antisymm (aux j i hi he.symm) (aux i j hj he)

/-- Uniform bounded multiplicative loss for the actual first visit. -/
theorem first_scaled {t x : ℕ} (hx : 0 < x) (ht : ReachesShortcut t x) :
    (3:ℝ)^oddVisit t x * (x:ℝ) ≤ 2^shortcutVisit t x * (t:ℝ) ∧
    (2:ℝ)^shortcutVisit t x * (t:ℝ) ≤ 3^oddVisit t x * (x:ℝ) * Real.exp 152 := by
  have hl := Digit.homogeneous_le (shortcutVisit t x) x
  have hh := exp_upper x (shortcutVisit t x) hx
  rw [shortcutVisit_spec ht] at hl hh
  constructor
  · unfold oddVisit
    exact_mod_cast hl
  · exact hh.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (reciprocal_prefix _ _ (first_inj ht))) (by positivity))

/-- Comparing two starts in the same multiplicative range costs a
bounded number of shortcut steps, independently of first-visit times. -/
theorem visits_order {t : ℕ} (ht : t%6 ≠ 4) (D : ℕ) :
    ∃ m : ℕ, ∀ x y : ℕ, 0 < x → 0 < y → ReachesTarget t x → ReachesTarget t y →
      y ≤ D*x → shortcutVisit t x + m ≤ shortcutVisit t y → visit t x ≤ visit t y := by
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt ((D:ℝ) * Real.exp 152)
    (show (1:ℝ) < 2 by norm_num)
  refine ⟨m, ?_⟩
  intro x y hx hy htx hty hyx hc
  have hx' := (first_scaled hx ((reachesTarget_iff_shortcut t x ht).mp htx)).1
  have hy' := (first_scaled hy ((reachesTarget_iff_shortcut t y ht).mp hty)).2
  have hscale : (y:ℝ) * Real.exp 152 ≤ x * 2^m := by
    calc
      _ ≤ ((D:ℝ)*x) * Real.exp 152 :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hyx) (Real.exp_pos _).le
      _ = x * ((D:ℝ) * Real.exp 152) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hm.le (Nat.cast_nonneg _)
  have ho : oddVisit t x ≤ oddVisit t y := by
    apply (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 3)).mp
    apply le_of_mul_le_mul_right _ (show 0 < (x:ℝ) * 2^m by positivity)
    calc
      _ = (3:ℝ)^oddVisit t x * x * 2^m := by ring
      _ ≤ (2:ℝ)^shortcutVisit t x * t * 2^m :=
        mul_le_mul_of_nonneg_right hx' (by positivity)
      _ = (2:ℝ)^(shortcutVisit t x + m) * t := by rw [pow_add]; ring
      _ ≤ (2:ℝ)^shortcutVisit t y * t :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hc) (Nat.cast_nonneg _)
      _ ≤ _ := hy'
      _ = (3:ℝ)^oddVisit t y * ((y:ℝ) * Real.exp 152) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hscale (by positivity)
  rw [visit_eq_shortcut_add_odd _ _ ht, visit_eq_shortcut_add_odd _ _ ht]
  omega

end Collatz.Phase
