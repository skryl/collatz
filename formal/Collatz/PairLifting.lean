import Collatz.Pair
import Collatz.Fair

/-!
# Realizing the fair pair chain on binary residue classes

The two inputs share a suffix t, multiplied by 3 to the power of each
input's accumulated count. Its next digit runs through both choices for the
first input's parity. At a strict reversal of the counts we swap the inputs.
-/

namespace Collatz.Pair

/-- Indicator of failure to agree in both state and accumulated count. -/
noncomputable def unmerged (N p q x y : ℕ) : ℝ :=
  if p + oddInputs N x = q + oddInputs N y ∧ shortcut^[N] x = shortcut^[N] y
  then 0 else 1

/-- Average over a complete period of the common binary suffix. -/
noncomputable def meanUnmerged (N p q a b : ℕ) : ℝ :=
  (∑ t ∈ Finset.range (2 ^ N), unmerged N p q (a + 3 ^ p * t) (b + 3 ^ q * t)) /
    (2 : ℝ) ^ N

theorem unmerged_swap (N p q x y : ℕ) :
    unmerged N p q x y = unmerged N q p y x := by
  simp only [unmerged, eq_comm (a := p + oddInputs N x), eq_comm (a := shortcut^[N] x)]

theorem meanUnmerged_swap (N p q a b : ℕ) :
    meanUnmerged N p q a b = meanUnmerged N q p b a := by
  simp only [meanUnmerged, unmerged_swap (p := p) (q := q)]

private theorem split_period (f : ℕ → ℝ) (m : ℕ) :
    ∑ t ∈ Finset.range (2 * m), f t =
      (∑ t ∈ Finset.range m, f (2 * t)) + ∑ t ∈ Finset.range m, f (2 * t + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, Finset.sum_range_succ]
    ring

private theorem lift_digit (a p t : ℕ) :
    shortcut (a + 3 ^ p * (2 * t)) = shortcut a + 3 ^ (p + a % 2) * t := by
  rw [mul_left_comm, shortcut_add_two_mul, pow_add]
  ring

private theorem unmerged_even (N p q a b t : ℕ) :
    unmerged (N + 1) p q (a + 3 ^ p * (2 * t)) (b + 3 ^ q * (2 * t)) =
      unmerged N (p + a % 2) (q + b % 2)
        (shortcut a + 3 ^ (p + a % 2) * t) (shortcut b + 3 ^ (q + b % 2) * t) := by
  simp only [unmerged, oddInputs, Function.iterate_succ_apply, lift_digit]
  simp only [mul_left_comm (3 ^ p) 2, mul_left_comm (3 ^ q) 2, Nat.add_mul_mod_self_left]
  rw [Nat.add_comm (oddInputs N _) (a % 2), Nat.add_comm (oddInputs N _) (b % 2),
    ← Nat.add_assoc, ← Nat.add_assoc]

private noncomputable def after (N p q a b : ℕ) : ℝ :=
  meanUnmerged N (p + a % 2) (q + b % 2) (shortcut a) (shortcut b)

private theorem meanUnmerged_succ (N p q a b : ℕ) :
    meanUnmerged (N + 1) p q a b =
      (after N p q a b + after N p q (a + 3 ^ p) (b + 3 ^ q)) / 2 := by
  have he (x i t : ℕ) : x + 3 ^ i * (2 * t + 1) = x + 3 ^ i + 3 ^ i * (2 * t) := by
    ring
  unfold after meanUnmerged
  rw [pow_succ' (2 : ℕ), split_period]
  simp only [he, unmerged_even, pow_succ (2 : ℝ)]
  rw [← add_div, div_div]

theorem three_odd (k : ℕ) : 3 ^ k % 2 = 1 := by
  rw [Nat.pow_mod]
  simp

private theorem offset_even (k a b : ℕ) :
    ((b : ℤ) - 3 ^ k * a) % 2 = 0 ↔ a % 2 = b % 2 := by
  have hp : (3 : ℤ) ^ k % 2 = 1 := by exact_mod_cast three_odd k
  rw [Int.sub_emod, Int.mul_emod, hp, one_mul]
  omega

private theorem shortcut_even_twice {a : ℕ} (h : a % 2 = 0) :
    2 * (shortcut a : ℤ) = a := by
  simp only [shortcut, h, ↓reduceIte]
  omega

private theorem shortcut_odd_twice {a : ℕ} (h : a % 2 = 1) :
    2 * (shortcut a : ℤ) = 3 * (a : ℤ) + 1 := by
  simp only [shortcut, h, one_ne_zero, ↓reduceIte]
  omega

def raw (k a b : ℕ) : State := (k, (b : ℤ) - 3 ^ k * a)

/-- Read both branch parities from the offset and the first parity. A strict
reversal occurs exactly when the counts were tied and only the first input is odd. -/
theorem step_raw (k a b : ℕ) :
    step (raw k a b) (decide (a % 2 = 1)) =
      if a % 2 ≤ k + b % 2 then
        raw (k + b % 2 - a % 2) (shortcut a) (shortcut b)
      else raw (a % 2 - (k + b % 2)) (shortcut b) (shortcut a) := by
  unfold raw step
  simp only [offset_even]
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb
  · simp only [ha, hb, ↓reduceIte, Nat.add_zero,
      Nat.zero_le, Nat.sub_zero, Prod.mk.injEq, true_and]
    apply Int.ediv_eq_of_eq_mul_right (by decide)
    rw [mul_sub (2 : ℤ), shortcut_even_twice hb, mul_left_comm, shortcut_even_twice ha]
  · simp only [ha, hb, zero_ne_one, ↓reduceIte, decide_false, Bool.false_eq_true,
      Nat.zero_le, Nat.sub_zero, Prod.mk.injEq, true_and]
    apply Int.ediv_eq_of_eq_mul_right (by decide)
    rw [mul_sub (2 : ℤ), shortcut_odd_twice hb, mul_left_comm 2, shortcut_even_twice ha, pow_succ]
    ring
  · cases k with
    | zero =>
      simp only [ha, hb, one_ne_zero, ↓reduceIte, decide_true, Nat.add_zero,
        (by decide : ¬ (1 : ℕ) ≤ 0), Nat.sub_zero, Prod.mk.injEq, true_and, pow_zero, one_mul,
        pow_one]
      apply Int.ediv_eq_of_eq_mul_right (by decide)
      rw [mul_sub (2 : ℤ), shortcut_odd_twice ha, mul_left_comm 2, shortcut_even_twice hb]
      ring
    | succ k =>
      simp only [ha, hb, one_ne_zero, ↓reduceIte, decide_true, Nat.add_zero,
        Nat.succ_ne_zero, Nat.succ_le_succ, Nat.zero_le, Nat.succ_sub_one, Prod.mk.injEq,
        true_and]
      apply Int.ediv_eq_of_eq_mul_right (by decide)
      rw [mul_sub (2 : ℤ), shortcut_even_twice hb, mul_left_comm 2, shortcut_odd_twice ha, pow_succ]
      ring
  · simp only [ha, hb, ↓reduceIte, decide_true, Nat.succ_le_succ, Nat.zero_le,
      Nat.add_sub_cancel, Prod.mk.injEq, true_and]
    apply Int.ediv_eq_of_eq_mul_right (by decide)
    rw [mul_sub (2 : ℤ), shortcut_odd_twice hb, mul_left_comm 2, shortcut_odd_twice ha]
    ring

private theorem after_eq_fair (N : ℕ)
    (ih : ∀ p k a b, meanUnmerged N p (p + k) a b = fair step N alive (raw k a b))
    (p k a b : ℕ) :
    after N p (p + k) a b =
      fair step N alive (step (raw k a b) (decide (a % 2 = 1))) := by
  unfold after
  rw [step_raw]
  split
  · have he : p + k + b % 2 = p + a % 2 + (k + b % 2 - a % 2) := by omega
    rw [he, ih]
  · have he : p + a % 2 = p + k + b % 2 + (a % 2 - (k + b % 2)) := by omega
    rw [meanUnmerged_swap, he, ih]

theorem raw_lift (p k a b : ℕ) :
    raw k (a + 3 ^ p) (b + 3 ^ (p + k)) = raw k a b := by
  simp only [raw, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Prod.mk.injEq, true_and]
  rw [pow_add]
  ring

private theorem mean_raw (N p k a b : ℕ) :
    meanUnmerged N p (p + k) a b = fair step N alive (raw k a b) := by
  induction N generalizing p k a b with
  | zero =>
    cases k with
    | zero => simp [meanUnmerged, unmerged, alive, raw, oddInputs, sub_eq_zero, eq_comm]
    | succ k => simp [meanUnmerged, unmerged, alive, raw, oddInputs]
  | succ N ih =>
    rw [meanUnmerged_succ, after_eq_fair N ih, after_eq_fair N ih, raw_lift, fair_succ]
    have ho : (a + 3 ^ p) % 2 = (a % 2 + 1) % 2 := by
      rw [Nat.add_mod, three_odd]
    rw [ho]
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;> simp [ha, add_comm]

/-- The finite fair-chain survival probability is the exact proportion of
binary lifts with unequal charges or unequal endpoints. -/
theorem meanUnmerged_eq_fair (N p k a b : ℕ) :
    meanUnmerged N p (p + k) a b = fair step N alive (k, (b : ℤ) - 3 ^ k * a) :=
  mean_raw N p k a b

/-- The same identity as a count of failing lifts divided by the period. -/
theorem card_unmerged_eq_fair (N p k a b : ℕ) :
    ((Finset.range (2 ^ N)).filter (fun t =>
      p + oddInputs N (a + 3 ^ p * t) ≠ p + k + oddInputs N (b + 3 ^ (p + k) * t) ∨
        shortcut^[N] (a + 3 ^ p * t) ≠ shortcut^[N] (b + 3 ^ (p + k) * t))).card /
      (2 : ℝ) ^ N = fair step N alive (k, (b : ℤ) - 3 ^ k * a) := by
  rw [← meanUnmerged_eq_fair, meanUnmerged, ← Finset.sum_boole]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  unfold unmerged
  split <;> split <;> first | rfl | tauto

/-- Equal initial counts give the ordinary comparison of two fixed shifts. -/
theorem shifts_eq_fair (N a b : ℕ) :
    (∑ t ∈ Finset.range (2 ^ N), unmerged N 0 0 (a + t) (b + t)) / (2 : ℝ) ^ N =
      fair step N alive (0, (b : ℤ) - a) := by
  simpa [meanUnmerged] using meanUnmerged_eq_fair N 0 0 a b

end Collatz.Pair
