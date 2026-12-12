import Collatz.BlockLifting

/-!
# Controlling endpoint deviations in a binary block

The center is advanced by the same digit as the family. Relative to this
center each point has a contracting square-root moment. Mergers can only
decrease the sum of these nonnegative moments. Separate deterministic
estimates allow a new center of zero at the start of any later segment.
-/

namespace Collatz.Block

open Finset

/-! ## One fresh bit -/

private theorem dev_update (z : ℝ) (u : Point) (b : Bool) {e : ℕ}
    (he : (u.2 + 3 ^ u.1 * b.toNat) % 2 = e) :
    dev (center z b) (next u b) =
      Real.sqrt |(3 : ℝ) ^ e / 2 * (u.2 - (3 : ℝ) ^ u.1 * z) + e / 2| := by
  let y := u.2 + 3 ^ u.1 * b.toNat
  have h : 2 * shortcut y = 3 ^ e * y + e := by
    change y % 2 = e at he
    rw [← he]
    rcases Nat.mod_two_eq_zero_or_one y with h | h <;> simp [shortcut, h] <;> omega
  have hr : 2 * (shortcut y : ℝ) = (3 : ℝ) ^ e * y + e := by exact_mod_cast h
  change Real.sqrt |(shortcut y : ℝ) - (3 : ℝ) ^ (u.1 + y % 2) * ((z + b.toNat) / 2)| = _
  rw [show y % 2 = e from he, pow_add]
  apply congrArg (fun x : ℝ => Real.sqrt |x|)
  unfold y at hr ⊢
  push_cast at hr
  linarith only [hr]

private theorem dev_branch (z : ℝ) (u : Point) (b : Bool) {e : ℕ}
    (he : (u.2 + 3 ^ u.1 * b.toNat) % 2 = e) {r : ℝ}
    (hr : 0 ≤ r) (hc : (3 : ℝ) ^ e / 2 ≤ r ^ 2) :
    dev (center z b) (next u b) ≤ r * dev z u + 1 := by
  let x := (u.2 : ℝ) - (3 : ℝ) ^ u.1 * z
  have he' : (e : ℝ) ≤ 1 := by exact_mod_cast (show e ≤ 1 by omega)
  rw [dev_update z u b he]
  change Real.sqrt |_| ≤ r * Real.sqrt |x| + 1
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  calc
    _ ≤ |(3 : ℝ) ^ e / 2 * x| + |(e : ℝ) / 2| := abs_add_le _ _
    _ ≤ r ^ 2 * |x| + 1 := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3 ^ e / 2),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ e / 2)]
      exact add_le_add (mul_le_mul_of_nonneg_right hc (abs_nonneg _)) (by linarith)
    _ ≤ (r * Real.sqrt |x| + 1) ^ 2 := by
      rw [add_sq, mul_pow, Real.sq_sqrt (abs_nonneg _)]
      linarith [show 0 ≤ r * Real.sqrt |x| by positivity]

theorem dev_step (z : ℝ) (u : Point) :
    (dev (center z false) (next u false) + dev (center z true) (next u true)) / 2 ≤
      (31 / 32) * dev z u + 1 := by
  have he (b : Bool) (h : (u.2 + 3 ^ u.1 * b.toNat) % 2 = 0) :
      dev (center z b) (next u b) ≤ (708 / 1000) * dev z u + 1 :=
    dev_branch z u b h (by norm_num) (by norm_num)
  have ho (b : Bool) (h : (u.2 + 3 ^ u.1 * b.toNat) % 2 = 1) :
      dev (center z b) (next u b) ≤ (1225 / 1000) * dev z u + 1 :=
    dev_branch z u b h (by norm_num) (by norm_num)
  have hn : 0 ≤ dev z u := Real.sqrt_nonneg _
  have hp := Pair.three_odd u.1
  rcases Nat.mod_two_eq_zero_or_one u.2 with h | h
  · linarith only [hn, he false (by simpa using h), ho true (by simp; omega)]
  · linarith only [hn, ho false (by simpa using h), he true (by simp; omega)]

/-- The image sum charges only once for any point shared by two children. -/
theorem mass_step (z : ℝ) (S : Family) :
    (mass (center z false) (advance S false) + mass (center z true) (advance S true)) / 2 ≤
      (31 / 32) * mass z S + size S := by
  have h (b : Bool) : mass (center z b) (advance S b) ≤
      ∑ u ∈ S, dev (center z b) (next u b) :=
    sum_image_le_of_nonneg (fun _ _ => Real.sqrt_nonneg _)
  apply (div_le_div_of_nonneg_right (add_le_add (h false) (h true))
    (by norm_num : (0 : ℝ) ≤ 2)).trans
  have hs : size S = ∑ _u ∈ S, (1 : ℝ) := by simp [size]
  rw [← sum_add_distrib, div_eq_mul_inv, sum_mul, hs, mass, mul_sum, ← sum_add_distrib]
  exact sum_le_sum (fun u _ => by rw [← div_eq_mul_inv]; exact dev_step z u)

/-! ## Deterministic bounds at the beginning of a segment -/

theorem charge_advance_le {t : ℕ} {S : Family} (hq : ∀ u ∈ S, u.1 ≤ t) (b : Bool) :
    ∀ u ∈ advance S b, u.1 ≤ t + 1 := by
  intro u hu
  obtain ⟨w, hw, rfl⟩ := mem_advance.mp hu
  have := hq w hw
  simp only [next]
  omega

theorem endpoint_advance_le {t D : ℕ} {S : Family} (hq : ∀ u ∈ S, u.1 ≤ t)
    (hx : ∀ u ∈ S, u.2 + 1 ≤ 3 ^ t * (D + 1)) (b : Bool) :
    ∀ u ∈ advance S b, u.2 + 1 ≤ 3 ^ (t + 1) * (D + 1) := by
  intro u hu
  obtain ⟨w, hw, rfl⟩ := mem_advance.mp hu
  have hx' := hx w hw
  have hg : 3 ^ w.1 * b.toNat ≤ 3 ^ t * (D + 1) :=
    Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (hq w hw))
      (by cases b <;> simp)
  let y := w.2 + 3 ^ w.1 * b.toNat
  have hy : 2 * shortcut y ≤ 3 * y + 1 := by
    unfold shortcut
    split <;> omega
  change shortcut y + 1 ≤ _
  rw [pow_succ', mul_assoc]
  unfold y at hy ⊢
  omega

private theorem lift_bounds {D : ℕ} (n : ℕ) {a t : ℕ} {S : Family}
    (ha : a < 2 ^ n) (hq : ∀ u ∈ S, u.1 ≤ t)
    (hx : ∀ u ∈ S, u.2 + 1 ≤ 3 ^ t * (D + 1)) :
    (∀ u ∈ liftFamily n a S, u.1 ≤ t + n) ∧
    (∀ u ∈ liftFamily n a S, u.2 + 1 ≤ 3 ^ (t + n) * (D + 1)) := by
  induction n generalizing a t S with
  | zero =>
    have : a = 0 := by simpa using ha
    simpa [this] using And.intro hq hx
  | succ n ih =>
    rw [pow_succ] at ha
    let b := decide (a % 2 = 1)
    have hb : a = 2 * (a / 2) + b.toNat := by
      rcases Nat.mod_two_eq_zero_or_one a with h | h <;> simp [b, h] <;> omega
    have hd : a / 2 < 2 ^ n := by omega
    rw [hb, liftFamily_succ, show t + (n + 1) = t + 1 + n by omega]
    exact ih hd (charge_advance_le hq b) (endpoint_advance_le hq hx b)

/-- Every possible suffix of length `t` gives the same bounds on the
charges and endpoints, independently of the width of the unrevealed part. -/
theorem liftFamily_initial_bounds {t a D : ℕ} (ha : a < 2 ^ t) :
    (∀ u ∈ liftFamily t a (initial D 1), u.1 ≤ t) ∧
    (∀ u ∈ liftFamily t a (initial D 1), u.2 + 1 ≤ 3 ^ t * (D + 1)) := by
  have hq : ∀ u ∈ initial D 1, u.1 ≤ 0 := by
    intro u hu
    obtain ⟨i, _, rfl⟩ := mem_image.mp hu
    exact Nat.le_refl _
  have hx : ∀ u ∈ initial D 1, u.2 + 1 ≤ 3 ^ 0 * (D + 1) := by
    intro u hu
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
    have := mem_range.mp hi
    simp
    omega
  simpa only [Nat.zero_add] using lift_bounds t ha hq hx

/-- A fresh center of zero costs at most `4^t` per point once the
elapsed time dominates the binary logarithm of the initial width. -/
theorem mass_zero_le {m t D : ℕ} (hm : 0 < m) (ht : m ^ 2 ≤ t) (hD : D ≤ 2 ^ (m ^ 2))
    (S : Family) (hx : ∀ u ∈ S, u.2 + 1 ≤ 3 ^ t * (D + 1)) :
    mass 0 S ≤ (4 : ℝ) ^ t * size S := by
  have ht' : 0 < t := lt_of_lt_of_le (by positivity : 0 < m ^ 2) ht
  have hD' : D + 1 ≤ 4 ^ t := calc
    D + 1 ≤ 2 ^ t + 1 :=
      Nat.add_le_add_right (hD.trans (Nat.pow_le_pow_right (by decide) ht)) _
    _ ≤ 2 ^ (t + 1) := by
      rw [pow_succ]
      have := Nat.one_le_two_pow (n := t)
      omega
    _ ≤ 2 ^ (2 * t) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = 4 ^ t := by rw [pow_mul]; rfl
  have hs : (4 : ℝ) ^ t * size S = ∑ _u ∈ S, (4 : ℝ) ^ t :=
    by simp [size, mul_comm]
  rw [hs]
  apply sum_le_sum
  intro u hu
  have hu' : u.2 ≤ (4 ^ t) ^ 2 := by
    rw [sq]
    exact (Nat.le_of_succ_le (hx u hu)).trans
      (Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) hD')
  simp only [dev, mul_zero, sub_zero, abs_of_nonneg (show (0 : ℝ) ≤ u.2 by positivity)]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, by exact_mod_cast hu'⟩

end Collatz.Block
