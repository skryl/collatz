import Collatz.CarryRoots
import Mathlib.Data.List.Induction

/-!
# Integer arithmetic for inverse words

A word is read outward from a given root. Its numerator records the
successive divisions by three after clearing all binary denominators.
The total, length and numerator recover every positive word.
-/

namespace Collatz.Carry

/-- All gaps in the word are strictly positive. -/
def Positive (w : List ℕ) : Prop := ∀ e ∈ w, 0 < e

@[simp] theorem positive_nil : Positive [] := by simp [Positive]

@[simp] theorem positive_cons {e : ℕ} {w : List ℕ} :
    Positive (e :: w) ↔ 0 < e ∧ Positive w := by simp [Positive]

@[simp] theorem positive_append {w u : List ℕ} :
    Positive (w ++ u) ↔ Positive w ∧ Positive u := by
  simp [Positive, or_imp, forall_and]

/-- Numerator of the affine offset after multiplication by two to
the power of the total gap. -/
def code : List ℕ → ℕ
  | [] => 0
  | _ :: w => 2 ^ w.sum + 3 * code w

@[simp] theorem code_nil : code [] = 0 := rfl

@[simp] theorem code_cons (e : ℕ) (w : List ℕ) :
    code (e :: w) = 2 ^ w.sum + 3 * code w := rfl

theorem code_append (w u : List ℕ) :
    code (w ++ u) = 2 ^ u.sum * code w + 3 ^ w.length * code u := by
  induction w with
  | nil => simp
  | cons e w ih =>
    rw [List.cons_append, code_cons, ih, code_cons, List.sum_append, pow_add,
      List.length_cons, pow_succ]
    ring

/-- Two legal choices among the first six gaps at any unit. -/
theorem two_steps {x : ℕ} (hx : x % 3 ≠ 0) :
    ∃ e f y z : ℕ, 0 < e ∧ e < f ∧ f ≤ 6 ∧ 2 ^ e * x = 3*y+1 ∧
      2 ^ f * x = 3*z+1 ∧ y % 3 ≠ 0 ∧ z % 3 ≠ 0 := by
  have hmod := Nat.mod_mod_of_dvd x (show 3 ∣ 9 by decide)
  have hr : x % 9 = 1 ∨ x % 9 = 2 ∨ x % 9 = 4 ∨ x % 9 = 5 ∨ x % 9 = 7 ∨ x % 9 = 8 := by
    omega
  rcases hr with h | h | h | h | h | h
  · refine ⟨2, 4, 12 * (x/9) + 1, 48 * (x/9) + 5, ?_⟩
    norm_num
    omega
  · refine ⟨1, 3, 6 * (x/9) + 1, 24 * (x/9) + 5, ?_⟩
    norm_num
    omega
  · refine ⟨2, 6, 12 * (x/9) + 5, 192 * (x/9) + 85, ?_⟩
    norm_num
    omega
  · refine ⟨3, 5, 24 * (x/9) + 13, 96 * (x/9) + 53, ?_⟩
    norm_num
    omega
  · refine ⟨4, 6, 48 * (x/9) + 37, 192 * (x/9) + 149, ?_⟩
    norm_num
    omega
  · refine ⟨1, 5, 6 * (x/9) + 5, 96 * (x/9) + 85, ?_⟩
    norm_num
    omega


/-- The numerator has a simple bound in terms of the two totals. -/
theorem code_le (w : List ℕ) : code w ≤ 3 ^ w.length * 2 ^ w.sum := by
  suffices h : code w + 2 ^ w.sum ≤ 3 ^ w.length * 2 ^ w.sum from (Nat.le_add_right _ _).trans h
  induction w with
  | nil => simp
  | cons e w ih =>
    have ht := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_add_left w.sum e)
    have hz := Nat.mul_le_mul_left (3 ^ w.length) ht
    have hp : 1 ≤ 3 ^ w.length := by exact Nat.one_le_pow _ _ (by decide)
    rw [code_cons, List.length_cons, List.sum_cons, pow_succ]
    nlinarith only [ih, hz, ht, Nat.zero_le (2 ^ w.sum),
      Nat.mul_le_mul_right (2 ^ (e + w.sum)) hp]

/-- Removing the leading gap preserves the terminal congruence
after reducing the precision by one trit. -/
theorem within_of_code_mod {w : List ℕ} {x y : ℕ}
    (hw : Positive w) (hy : y % 3 ≠ 0)
    (hc : 2 ^ w.sum * x ≡ 3 ^ w.length * y + code w [MOD 3 ^ (w.length + 1)]) :
    Within w.length w.sum x := by
  induction w generalizing x with
  | nil =>
    simp [Nat.ModEq] at hc
    exact (show x % 3 ≠ 0 by omega)
  | cons e w ih =>
    obtain ⟨he, hw⟩ := positive_cons.mp hw
    rw [code_cons, List.sum_cons, List.length_cons, pow_add 2 e w.sum, pow_succ' 3 (w.length+1),
      pow_succ' 3 w.length] at hc
    have hmod := hc.of_dvd (dvd_mul_right 3 (3 * 3 ^ w.length))
    have h₀ : 2 ^ e * x ≡ 1 [MOD 3] := by
      apply Nat.ModEq.cancel_left_of_coprime
        (((show Nat.Coprime 3 2 by decide).pow_right w.sum).gcd_eq_one)
      rw [show 2 ^ e * 2 ^ w.sum * x = 2 ^ w.sum * (2 ^ e * x) by ring,
        show 3 * 3 ^ w.length * y + (2 ^ w.sum + 3 * code w) =
          3 * (3 ^ w.length * y + code w) + 2 ^ w.sum by ring] at hmod
      simpa [Nat.ModEq] using hmod
    let z := 2 ^ e * x / 3
    have hz : 2 ^ e * x = 3 * z + 1 := by
      unfold Nat.ModEq at h₀
      unfold z
      omega
    have hr : 2 ^ w.sum * z ≡ 3 ^ w.length * y + code w [MOD 3 ^ (w.length + 1)] := by
      rw [pow_succ' 3 w.length]
      apply Nat.ModEq.mul_left_cancel' (show (3 : ℕ) ≠ 0 by decide)
      apply Nat.ModEq.add_right_cancel' (2 ^ w.sum)
      rw [show 2 ^ e * 2 ^ w.sum * x = 2 ^ w.sum * (2 ^ e * x) by ring, hz,
        show 2 ^ w.sum * (3 * z + 1) = 3 * (2 ^ w.sum * z) + 2 ^ w.sum by ring,
        show 3 * 3 ^ w.length * y + (2 ^ w.sum + 3 * code w) =
          3 * (3 ^ w.length * y + code w) + 2 ^ w.sum by ring] at hc
      exact hc
    rw [List.length_cons, List.sum_cons, Within]
    refine ⟨e, z, he, by omega, hz, ?_⟩
    simpa using ih hw hr

theorem within_of_code {w : List ℕ} {x y : ℕ}
    (hw : Positive w) (hy : y % 3 ≠ 0)
    (hc : 2 ^ w.sum * x = 3 ^ w.length * y + code w) :
    Within w.length w.sum x :=
  within_of_code_mod hw hy (by rw [hc])

theorem code_of_within {n s x : ℕ} (h : Within n s x) :
    ∃ w : List ℕ, Positive w ∧ w.length = n ∧ w.sum ≤ s ∧
      ∃ y : ℕ, y % 3 ≠ 0 ∧ 2 ^ w.sum * x = 3 ^ n * y + code w := by
  induction n generalizing s x with
  | zero => exact ⟨[], positive_nil, rfl, Nat.zero_le _, x, h, by simp⟩
  | succ n ih =>
    obtain ⟨e, z, he, hes, hz, hz'⟩ := h
    obtain ⟨w, hw, hl, hs, y, hy, hc⟩ := ih hz'
    refine ⟨e :: w, positive_cons.mpr ⟨he, hw⟩, by simp [hl], ?_, y, hy, ?_⟩
    · rw [List.sum_cons]
      omega
    · rw [code_cons, List.sum_cons, pow_add, pow_succ,
        show 2 ^ e * 2 ^ w.sum * x = 2 ^ w.sum * (2 ^ e * x) by ring, hz,
        show 2 ^ w.sum * (3 * z + 1) = 3 * (2 ^ w.sum * z) + 2 ^ w.sum by ring, hc]
      ring

private theorem sum_pos {w : List ℕ} (hw : Positive w) (hn : w ≠ []) : 0 < w.sum := by
  cases w with
  | nil => contradiction
  | cons e w => exact Nat.add_pos_left (positive_cons.mp hw).1 _

theorem code_mod_two {w : List ℕ} (hw : Positive w) (hn : w ≠ []) : code w % 2 = 1 := by
  induction w with
  | nil => contradiction
  | cons e w ih =>
    by_cases h : w = []
    · simp [h]
    have hw' := (positive_cons.mp hw).2
    have h₂ := ih hw' h
    have h₀ : 2 ∣ (2 : ℕ) ^ w.sum := dvd_pow_self _ (sum_pos hw' h).ne'
    rw [code_cons]
    omega

private theorem last_le {e f i x y : ℕ} (hi : 0 < i) (hx : x % 2 = 1)
    (h : 2 ^ e * x ≡ 2 ^ f * y [MOD 2 ^ (i + e)]) : f ≤ e := by
  by_contra! hef
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show e + 1 ≤ f by omega)
  rw [Nat.add_assoc, pow_add 2 e (1 + d), mul_assoc, Nat.add_comm i e, pow_add 2 e i] at h
  have hm := Nat.ModEq.mul_left_cancel' (show (2 : ℕ) ^ e ≠ 0 by positivity) h
  have hh := hm.of_dvd (dvd_pow_self 2 hi.ne')
  rw [pow_add, pow_one] at hh
  unfold Nat.ModEq at hh
  rw [hx, mul_assoc] at hh
  omega

/-- Reading the last gap uses only the binary residue of the numerator.
The total supplies the first gap once all later ones are known. -/
theorem code_injective_mod {w u : List ℕ}
    (hw : Positive w) (hu : Positive u) (hl : w.length = u.length)
    (hs : w.sum = u.sum) (hc : code w ≡ code u [MOD 2 ^ w.sum]) : w = u := by
  induction w using List.reverseRecOn generalizing u with
  | nil => exact (List.length_eq_zero_iff.mp hl.symm).symm
  | append_singleton w e ih =>
    induction u using List.reverseRecOn with
    | nil => simp at hl
    | append_singleton u f _ =>
      simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hl
      simp only [List.sum_append, List.sum_singleton] at hs
      by_cases hn : w = []
      · have hu₀ := List.length_eq_zero_iff.mp (hl.symm.trans (by simp [hn]))
        simp [hn, hu₀] at hs
        simp [hn, hu₀, hs]
      have hm : u ≠ [] := by
        intro h
        simp [h] at hl
        contradiction
      have hw' := (positive_append.mp hw).1
      have hu' := (positive_append.mp hu).1
      simp only [code_append, code_cons, code_nil, List.sum_append, List.sum_singleton,
        List.sum_nil, pow_zero, mul_zero, add_zero, mul_one, hl] at hc
      have h := Nat.ModEq.add_right_cancel' _ hc
      have hfe := last_le (sum_pos hw' hn) (code_mod_two hw' hn) h
      have h' := h.symm
      rw [hs] at h'
      have hef := last_le (sum_pos hu' hm) (code_mod_two hu' hm) h'
      obtain rfl := Nat.le_antisymm hef hfe
      rw [Nat.add_comm w.sum e, pow_add] at h
      have hwu := ih hw' hu' hl (by omega) (Nat.ModEq.mul_left_cancel' (by positivity) h)
      rw [hwu]

theorem code_injective {w u : List ℕ}
    (hw : Positive w) (hu : Positive u) (hl : w.length = u.length)
    (hs : w.sum = u.sum) (hc : code w = code u) : w = u :=
  code_injective_mod hw hu hl hs (by rw [hc])

end Collatz.Carry
