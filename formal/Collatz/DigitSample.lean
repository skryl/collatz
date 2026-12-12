import Collatz.DigitRow
import Collatz.DigitParity
import Collatz.DigitProjection

/-!
# Sampling an odd progression over complete binary periods

For each binary residue, the endpoints lie on a ternary progression.
Its initial term is already the least nonnegative residue when the
original progression starts within its first period.
-/

namespace Collatz.Digit

open Finset

noncomputable def sample (t g M b : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ i ∈ range (2^t*M), f (shortcut^[t] (b+3^g*i))) / ((2:ℝ)^t*M)

/-- Split an interval into complete periods and group by residue. -/
theorem split_sum (a m : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ range (a*m), f i) = ∑ u ∈ range a, ∑ z ∈ range m, f (u+a*z) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, sum_range_add, ih]
    simp_rw [sum_range_succ, sum_add_distrib, Nat.add_comm (a*m)]

/-- A complete binary period scaled by q maps inside the corresponding
period scaled by the odd multiplier of the trajectory. -/
theorem entry_bound (t q x : ℕ) (hx : x < 2^t * q) :
    shortcut^[t] x < 3^(oddInputs t x) * q := by
  induction t generalizing x q with
  | zero => simpa [oddInputs] using hx
  | succ t ih =>
    rw [pow_succ', Nat.mul_assoc] at hx
    rw [Function.iterate_succ_apply, oddInputs, pow_add, Nat.mul_assoc]
    apply ih
    rw [Nat.mul_left_comm]
    rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [shortcut, h] <;> omega

private theorem endpoint_lt (t g b u : ℕ) (hb : b < 3^g) (hu : u < 2^t) :
    shortcut^[t] (b+3^g*u) < 3^(oddInputs t (b+3^g*u)+g) := by
  rw [pow_add]
  apply entry_bound
  calc
    b+3^g*u < 3^g+3^g*u := Nat.add_lt_add_right hb _
    _ = 3^g*(u+1) := by ring
    _ ≤ 3^g*2^t := Nat.mul_le_mul_left _ hu
    _ = 2^t*3^g := Nat.mul_comm _ _

private theorem endpoint_mod (t g b u : ℕ) :
    2^t * shortcut^[t] (b+3^g*u) ≡
      2^t * shortcut^[t] (b+3^g*u) - 3^(oddInputs t (b+3^g*u)) * (b+3^g*u) +
        3^(oddInputs t (b+3^g*u)) * b [MOD 3^(oddInputs t (b+3^g*u)+g)] := by
  let p := oddInputs t (b+3^g*u)
  let y := 2^t * shortcut^[t] (b+3^g*u)
  have he : y - 3^p * (b+3^g*u) + 3^p * (b+3^g*u) = y :=
    Nat.sub_add_cancel (homogeneous_le _ _)
  calc
    y = (y - 3^p * (b+3^g*u) + 3^p * b) + 3^(p+g) * u := by
      rw [pow_add, Nat.add_assoc, Nat.mul_assoc, ← Nat.mul_add, he]
    _ ≡ _ [MOD 3^(p+g)] := Nat.add_mul_mod_self_left _ _ _

private theorem sample_row (t g M b u : ℕ) (f : ℕ → ℝ)
    (hb : b < 3^g) (hu : u < 2^t) :
    (∑ z ∈ range M, f (shortcut^[t] (b+3^g*(u+2^t*z)))) / M =
      row t g M f (oddInputs t (b+3^g*u))
        (2^t * shortcut^[t] (b+3^g*u) - 3^(oddInputs t (b+3^g*u)) * (b+3^g*u) +
          3^(oddInputs t (b+3^g*u)) * b) := by
  have hlift (z : ℕ) : shortcut^[t] (b+3^g*(u+2^t*z)) =
      shortcut^[t] (b+3^g*u) + 3^(oddInputs t (b+3^g*u)+g) * z := by
    rw [show b+3^g*(u+2^t*z) = b+3^g*u+2^t*(3^g*z) by ring, shortcut_lift, pow_add,
      Nat.mul_assoc (3^oddInputs t (b+3^g*u))]
  rw [row, rowResidue_eq_mod _ _ _ _ (endpoint_mod t g b u),
    Nat.mod_eq_of_lt (endpoint_lt t g b u hb hu)]
  simp only [hlift]

/-- A sample over complete binary periods equals the projection of the
least-residue rows for every observable, including the empty sample. -/
theorem sample_eq_projection (t g M b : ℕ) (f : ℕ → ℝ) (hb : b < 3^g) :
    sample t g M b f = projection t b (row t g M f) := by
  let H (p z : ℕ) := row t g M f p (z + 3^p*b)
  change sample t g M b f = (∑ w ∈ range (2^t), H (ones t w) (num t w)) / 2^t
  rw [← reindex t g b H, sample, split_sum, mul_comm ((2:ℝ)^t), div_mul_eq_div_div, sum_div]
  congr 1
  exact sum_congr rfl fun u hu => sample_row t g M b u f hb (mem_range.mp hu)

end Collatz.Digit
