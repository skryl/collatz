import Collatz.Pair

/-!
# Absorbing words from count gap zero

The bit at each step denotes the parity of the current lower-count base.
At level zero, one or two bits reduce the absolute offset unless it is
already at most one. The two nonzero boundary states need three bits.
-/

namespace Collatz.Pair

private theorem word_even (c : ℤ) (h : c % 2 = 0) :
    step (0, c) false = (0, c / 2) := by
  simp [step, h]

private theorem word_three (c : ℤ) (h : c % 4 = 3) :
    step (step (0, c) false) true = (0, (3 * c - 1) / 4) := by
  have h₀ : c % 2 ≠ 0 := by omega
  have h₁ : ((3 * c + 1) / 2) % 2 ≠ 0 := by omega
  simp [step, h₀, h₁]
  omega

private theorem word_one (c : ℤ) (h : c % 4 = 1) :
    step (step (0, c) true) true = (0, -(3 * c + 1) / 4) := by
  have h₀ : c % 2 ≠ 0 := by omega
  have h₁ : ((1 - 3 * c) / 2) % 2 ≠ 0 := by omega
  simp [step, h₀, h₁]
  omega

/-- A word of length at most three per unit of absolute offset suffices. -/
theorem absorb_word_le (B : ℕ) (c : ℤ) (hc : c.natAbs ≤ B) :
    ∃ w : List Bool, w.length ≤ 3 * B ∧ w.foldl step (0, c) = (0, 0) := by
  induction B generalizing c with
  | zero =>
    have hz : c = 0 := by omega
    subst c
    exact ⟨[], by decide, rfl⟩
  | succ B ih =>
    by_cases hz : c = 0
    · subst c
      exact ⟨[], Nat.zero_le _, rfl⟩
    by_cases hp : c = 1
    · subst c
      exact ⟨[false, false, true], by simp, by decide⟩
    by_cases hn : c = -1
    · subst c
      exact ⟨[true, false, true], by simp, by decide⟩
    by_cases he : c % 2 = 0
    · obtain ⟨w, hw, hw'⟩ := ih (c / 2) (by omega)
      refine ⟨false :: w, ?_, ?_⟩
      · simp only [List.length_cons]
        omega
      · rw [List.foldl_cons, word_even c he, hw']
    by_cases ht : c % 4 = 3
    · obtain ⟨w, hw, hw'⟩ := ih ((3 * c - 1) / 4) (by omega)
      refine ⟨false :: true :: w, ?_, ?_⟩
      · simp only [List.length_cons]
        omega
      · rw [List.foldl_cons, List.foldl_cons, word_three c ht, hw']
    · have ho : c % 4 = 1 := by omega
      obtain ⟨w, hw, hw'⟩ := ih (-(3 * c + 1) / 4) (by omega)
      refine ⟨true :: true :: w, ?_, ?_⟩
      · simp only [List.length_cons]
        omega
      · rw [List.foldl_cons, List.foldl_cons, word_one c ho, hw']

/-- Every zero-gap state admits a finite absorbing word. -/
theorem absorb_word (c : ℤ) :
    ∃ w : List Bool, w.foldl step (0, c) = (0, 0) := by
  obtain ⟨w, _, hw⟩ := absorb_word_le c.natAbs c le_rfl
  exact ⟨w, hw⟩

@[simp] theorem foldl_step_zero (w : List Bool) :
    w.foldl step (0, 0) = (0, 0) := by
  induction w with
  | nil => rfl
  | cons b w ih => rw [List.foldl_cons, step_zero, ih]

/-- Every offset with absolute value at most B can use the same trial length. -/
theorem uniform_absorb_word (B : ℕ) (c : ℤ) (hc : c.natAbs ≤ B) :
    ∃ w : List Bool, w.length = 3 * B ∧ w.foldl step (0, c) = (0, 0) := by
  obtain ⟨w, hw, hw'⟩ := absorb_word_le B c hc
  refine ⟨w ++ List.replicate (3 * B - w.length) false, ?_, ?_⟩
  · rw [List.length_append, List.length_replicate, Nat.add_sub_of_le hw]
  · rw [List.foldl_append, hw', foldl_step_zero]

/-- The uniform statement with an integer absolute-value condition.
The trial length is positive even when the only allowed offset is zero. -/
theorem exists_uniform_absorb_word (B : ℕ) :
    ∃ b : ℕ, 0 < b ∧ ∀ c : ℤ, |c| ≤ (B : ℤ) →
      ∃ w : List Bool, w.length = b ∧ w.foldl step (0, c) = (0, 0) := by
  refine ⟨3 * (B + 1), by omega, ?_⟩
  intro c hc
  apply uniform_absorb_word (B + 1)
  rw [abs_le] at hc
  omega

end Collatz.Pair
