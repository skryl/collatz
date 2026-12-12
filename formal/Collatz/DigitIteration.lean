import Collatz.DigitSpacer
import Collatz.DigitAverage

/-!
# Repeated bounds for a ternary digit above the count

At each step leave a shorter tail to which the argument can be
applied again. The digit offset stays fixed throughout.
-/

namespace Collatz.Digit

open Finset

private theorem total_step (N n j L : ℕ) (hL : 3 ≤ L) (hn : L^10 ≤ n)
    (hj : j < n) (hN : 100*n ≤ N) :
    total N j ≤ 4800 / (L:ℝ) * total n j := by
  have hpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hs := total_sum_le (96*n) (n+n+j+1) L (by omega) hL (by omega)
  apply le_of_mul_le_mul_left _ hpos
  calc
    _ ≤ ((n+1 : ℕ) : ℝ) * total N j :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) (total_nonneg N j)
    _ ≤ _ := total_spacer N (96*n) n n j (by omega)
    _ ≤ 2 * (25 * ((96*n : ℕ) : ℝ) / L) * total n j :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by norm_num)) (total_nonneg n j)
    _ = _ := by push_cast; ring

/-- A factor of 100 in available length pays for each power of the
one-step estimate. -/
theorem total_power (N n j d L : ℕ) (hL : 3 ≤ L) (hn : L^10 ≤ n) (hj : j < n)
    (hN : 100^d * n ≤ N) : total N j ≤ (4800 / (L:ℝ))^d := by
  induction d generalizing N with
  | zero =>
    rw [pow_zero]
    exact (sum_le_sum fun p _ => bias_le_mass N p j).trans_eq (mass_sum N)
  | succ d ih =>
    have h : n ≤ 100^d * n := Nat.le_mul_of_pos_left n (by positivity)
    rw [pow_succ', Nat.mul_assoc] at hN
    rw [pow_succ']
    exact (total_step N _ j L hL (hn.trans h) (hj.trans_le h) hN).trans
      (mul_le_mul_of_nonneg_left (ih _ le_rfl) (by positivity))

end Collatz.Digit
