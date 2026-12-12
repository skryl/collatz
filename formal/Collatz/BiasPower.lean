import Collatz.ClockApplication
import Collatz.Parity

/-!
# An elementary bound on parity words that avoid the small states
-/

namespace Collatz.Bias

open Finset Filter Topology Collatz.Clock Collatz.Mean
open scoped Classical

/-- A common time check for all positive starting values below 32. -/
private theorem small_check : ∀ n : Fin 31,
    shortcut^[70] (n.val+1) = 1 ∨ shortcut^[70] (n.val+1) = 2 := by
  decide +kernel

theorem small_visit (n : ℕ) (hn : 0 < n) (hu : n < 32) :
    ∃ j ≤ 71, shortcut^[j] n = 1 := by
  have hv := small_check ⟨n-1,by omega⟩
  simp only [Nat.sub_add_cancel hn] at hv
  rcases hv with h|h
  · exact ⟨70,by decide,h⟩
  · refine ⟨71,by decide,?_⟩
    rw [Function.iterate_succ_apply',h]
    rfl

private theorem single (n : ℕ) (hn : 32 ≤ n) :
    (2 * shortcut n)^5 ≤ 2^(8*(n%2)) * n^5 := by
  by_cases he : n%2 = 0
  · rw [show 2 * shortcut n = n by unfold shortcut; rw [ite_eq_left he]; omega, he]
    simp
  have ho : n%2 = 1 := by omega
  rw [ho, Nat.mul_one]
  have hs : 32 * (2 * shortcut n) ≤ 97*n := by
    unfold shortcut
    rw [ite_eq_right he]
    omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (32:ℕ)^5 by decide)
  calc
    _ = (32 * (2 * shortcut n))^5 := (mul_pow ..).symm
    _ ≤ (97*n)^5 := Nat.pow_le_pow_left hs _
    _ = 97^5 * n^5 := mul_pow ..
    _ ≤ _ := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ (by decide)

theorem prefix_bound (t n : ℕ)
    (ha : ∀ i < t, 32 ≤ shortcut^[i] n) :
    (2^t * shortcut^[t] n)^5 ≤ 2^(8*oddInputs t n) * n^5 := by
  induction t generalizing n with
  | zero => simp [oddInputs]
  | succ t ih =>
    have hs := ih (shortcut n) (fun i hi => by
      rw [← Function.iterate_succ_apply]
      exact ha _ (by omega))
    rw [Function.iterate_succ_apply, oddInputs, mul_add 8, pow_add _ (8*_),
      pow_succ' 2 t, mul_assoc, mul_pow]
    calc
      _ ≤ 2^5 * (2^(8*oddInputs t (shortcut n)) * (shortcut n)^5) :=
        Nat.mul_le_mul_left _ hs
      _ = 2^(8*oddInputs t (shortcut n)) * (2 * shortcut n)^5 := by rw [mul_pow]; ring
      _ ≤ _ := by
        rw [mul_assoc]
        exact Nat.mul_le_mul_left _ (single _ (ha 0 (by omega)))

theorem iter_pos {n : ℕ} (hn : 0 < n) (i : ℕ) : 0 < shortcut^[i] n := by
  induction i with
  | zero => exact hn
  | succ i ih => rw [Function.iterate_succ_apply']; exact shortcut_pos ih

/-- With too few odd inputs, an orbit has to have hit a small state. -/
theorem many_of_avoid (t n k : ℕ) (hn : 0 < n) (hu : n < 2^k)
    (ha : ∀ i < t, 32 ≤ shortcut^[i] n) :
    5*t < 8*oddInputs t n + 5*k := by
  have hh : (2:ℕ)^(5*t) < 2^(8*oddInputs t n + 5*k) := by
    rw [mul_comm 5 t, pow_mul, pow_add, mul_comm 5 k, pow_mul 2 k]
    exact lt_of_le_of_lt
      ((Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ (iter_pos hn t)) 5).trans
        (prefix_bound t n ha))
      (Nat.mul_lt_mul_of_pos_left
        (Nat.pow_lt_pow_left hu (by decide : (5:ℕ) ≠ 0)) (by positivity : 0 < (2:ℕ)^(8*oddInputs t n)))
  exact Nat.lt_of_not_ge fun h => hh.not_ge (Nat.pow_le_pow_right (by decide) h)

theorem many_of_fails (t n : ℕ) (hn : 0 < n) (hf : Fails n) :
    5*t < 8*oddInputs t n + 5*bits n := by
  apply many_of_avoid _ _ _ hn ((Nat.log2_lt hn.ne').mp (Nat.lt_succ_self n.log2))
  intro i _
  by_contra! h
  obtain ⟨j,_,hj⟩ := small_visit _ (iter_pos hn i) h
  exact (fails_shortcut_iterate i n).mpr hf ((reaches_iff_shortcut _).mpr ⟨j,hj⟩)



theorem ones (t : ℕ) :
    t ≤ 2*oddInputs t 1 ∧ 2*oddInputs t 1 ≤ t+1 ∧
    2*oddInputs t 2 ≤ t ∧ t ≤ 2*oddInputs t 2+1 := by
  induction t with
  | zero => simp [oddInputs]
  | succ t ih =>
    simp only [oddInputs, show shortcut 1 = 2 from rfl,
      show shortcut 2 = 1 from rfl]
    omega

theorem split_at_hit {z n : ℕ} (ht : ReachesShortcut z n)
    (j : ℕ) (hj : shortcutVisit z n ≤ j) :
    oddInputs j n = oddVisit z n + oddInputs (j-shortcutVisit z n) z := by
  conv => lhs; rw [← Nat.add_sub_of_le hj, oddInputs_add_steps, shortcutVisit_spec ht]
  rfl

end Collatz.Bias
