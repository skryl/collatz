import Collatz.CutHeight
import Collatz.CutDigits
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# First two moments at 21 binary steps

Count words by final height. The dynamic program uses the two possible
first bits to update the whole distribution. Integer checks after clearing
denominators give both bounds with units of one part in a hundred million.
-/

namespace Collatz.Cut.Tail

open Finset

private theorem total (f : ℕ → ℕ) (n : ℕ) :
    accumulate f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [accumulate]
  | succ n ih => rw [accumulate, ih, sum_range_succ]

private def tally (t h : ℕ) : ℕ :=
  ∑ w : Fin t → Fin 2, if height t w = h then 1 else 0

private theorem bound (t : ℕ) (w : Fin t → Fin 2) :
    height t w ≤ 17*t := by
  induction t with
  | zero => simp [height]
  | succ t ih =>
    have := ih (fun i => w i.succ)
    rw [height]
    split <;> omega

private theorem outside {t h : ℕ} (ht : t ≤ 21) (hh : 358 ≤ h) :
    tally t h = 0 := by
  apply sum_eq_zero
  intro w _
  have := bound t w
  exact ite_eq_right (by omega)

private theorem cons_value (t : ℕ) (j : Fin 2) (w : Fin t → Fin 2) :
    height (t+1) (Fin.cons j w) =
      if j = 0 then height t w + 17 else height t w - 10 := by
  simp [height]

private theorem update (t h : ℕ) :
    tally (t+1) h =
    (if 17 ≤ h then tally t (h-17) else 0) +
    (if h = 0 then ∑ i ∈ range 11, tally t i else tally t (h+10)) := by
  let e := Fin.consEquiv (n := t) (fun _ => Fin 2)
  let f := fun w : Fin (t+1) → Fin 2 => if height (t+1) w = h then 1 else (0 : ℕ)
  change ∑ w, f w = _
  rw [← Equiv.sum_comp e f, Fintype.sum_prod_type, Fin.sum_univ_two]
  congr 1
  · change (∑ w, if height (t+1) (Fin.cons 0 w) = h then 1 else (0 : ℕ)) = _
    simp only [cons_value, ite_true]
    split
    · apply sum_congr rfl
      intro w _
      exact if_congr (by omega) rfl rfl
    · apply sum_eq_zero
      intro w _
      exact ite_eq_right (by omega)
  · change (∑ w, if height (t+1) (Fin.cons 1 w) = h then 1 else (0 : ℕ)) = _
    simp only [cons_value, show (1 : Fin 2) ≠ 0 by decide, ite_false]
    split
    · unfold tally
      rw [sum_comm (s := range 11)]
      apply sum_congr rfl
      intro w _
      simp only [sum_ite_eq, mem_range]
      exact if_congr (by omega) rfl rfl
    · apply sum_congr rfl
      intro w _
      exact if_congr (by omega) rfl rfl

private theorem tally_eq {t h : ℕ} (ht : t ≤ 21) (hh : h < 358) :
    tally t h = multiplicity t h := by
  induction t generalizing h with
  | zero =>
    rw [tally, Fintype.sum_unique, height]
    exact (initial_row ⟨h,hh⟩).symm
  | succ t ih =>
    have ht' : t ≤ 21 := by omega
    rw [update, step_rows ⟨t,ht⟩ ⟨h,hh⟩]
    dsimp only
    congr 1
    · exact if_congr Iff.rfl (ih ht' (by omega)) rfl
    split
    · rw [total]
      apply sum_congr rfl
      intro i hi
      exact ih ht' (lt_trans (mem_range.mp hi) (by decide))
    · split
      · exact ih ht' (by assumption)
      · exact outside ht' (by omega)

private theorem distribution (f : ℕ → ℝ) :
    ∑ w : Fin 21 → Fin 2, f (height 21 w) =
      ∑ h ∈ range 358, (multiplicity 21 h : ℝ) * f h := by
  calc
    _ = ∑ w : Fin 21 → Fin 2, ∑ h ∈ range 358,
        if height 21 w = h then f h else 0 := by
      apply sum_congr rfl
      intro w _
      have hb : height 21 w < 358 := lt_of_le_of_lt (bound _ _) (by decide)
      simp only [sum_ite_eq, mem_range, hb, ite_true]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro h hh
      rw [← tally_eq (by decide) (mem_range.mp hh), tally, Nat.cast_sum, sum_mul]
      apply sum_congr rfl
      intro w _
      split <;> simp

private theorem sum_formula (p : ℕ) :
    (∑ w : Fin 21 → Fin 2, (((169:ℝ) / 176) ^ height 21 w) ^ p) * 176^(357*p) =
      (score p : ℝ) := by
  rw [distribution (fun h => (((169:ℝ) / 176) ^ h) ^ p), sum_mul,
    score, total, Nat.cast_sum]
  apply sum_congr rfl
  intro h hh
  have hle : h ≤ 357 := Nat.le_of_lt_succ (mem_range.mp hh)
  have hs : 357*p = h*p + (357-h)*p := by rw [← add_mul, Nat.add_sub_of_le hle]
  rw [hs, pow_add, ← pow_mul, div_pow]
  push_cast
  field_simp

private theorem moment_bound (p c : ℕ)
    (h : score p * 100000000 ≤ 2^21 * c * 176^(357*p)) :
    (∑ w : Fin 21 → Fin 2, (((169:ℝ) / 176) ^ height 21 w) ^ p) ≤
      2^21 * (c / 100000000 : ℝ) := by
  have hd : 0 < (176 : ℝ)^(357*p) := by positivity
  rw [← mul_le_mul_iff_left₀ hd, sum_formula, ← mul_div_assoc, div_mul_eq_mul_div,
      le_div_iff₀ (by norm_num : (0:ℝ) < 100000000)]
  exact_mod_cast h

set_option exponentiation.threshold 1000 in
set_option maxRecDepth 4000 in
theorem mean_one :
    (∑ w : Fin 21 → Fin 2, ((169:ℝ) / 176) ^ height 21 w) ≤
      2^21 * (11661043 / 100000000 : ℝ) := by
  simpa only [pow_one, Nat.cast_ofNat] using moment_bound 1 11661043 check_one

set_option exponentiation.threshold 1000 in
set_option maxRecDepth 4000 in
theorem mean_two :
    (∑ w : Fin 21 → Fin 2, (((169:ℝ) / 176) ^ height 21 w) ^ 2) ≤
      2^21 * (5701119 / 100000000 : ℝ) := by
  simpa only [Nat.cast_ofNat] using moment_bound 2 5701119 check_two

end Collatz.Cut.Tail
