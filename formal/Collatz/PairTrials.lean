import Collatz.PairWords
import Collatz.PairBounds

/-!
# Finite trials from a small zero-gap offset

A word of length b has mass 2⁻ᵇ in the fair tree. Summing the first b
survival probabilities gives a bounded potential whose one-step decrease
is exactly the probability of absorption during the trial.
-/

namespace Collatz.Pair

private theorem trial_survival_bounds (n : ℕ) (s : State) :
    0 ≤ fair step n alive s ∧ fair step n alive s ≤ 1 := by
  induction n generalizing s with
  | zero =>
    rw [fair_zero, alive]
    split <;> norm_num
  | succ n ih =>
    rw [fair_succ]
    obtain ⟨hl, hu⟩ := ih (step s false)
    obtain ⟨hl', hu'⟩ := ih (step s true)
    constructor <;> linarith

private theorem trial_survival_le (n : ℕ) (s : State) :
    fair step n alive s ≤ alive s := by
  by_cases hs : s = (0, 0)
  · subst s
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [fair_succ, step_zero, step_zero]
      linarith
  · have h : alive s = 1 := by simp [alive, hs]
    rw [h]
    exact (trial_survival_bounds n s).2

/-- One absorbing branch gives at least one unit of mass after multiplying
the probability of absorption by the number of possible words. -/
theorem absorption_mass_of_word (w : List Bool) (s : State)
    (hw : w.foldl step s = (0, 0)) :
    1 ≤ (2 : ℝ) ^ w.length * (1 - fair step w.length alive s) := by
  induction w generalizing s with
  | nil =>
    simp only [List.foldl_nil] at hw
    subst s
    simp [alive]
  | cons b w ih =>
    rw [List.foldl_cons] at hw
    have h := ih (step s b) hw
    have h' := mul_le_mul_of_nonneg_left (trial_survival_bounds w.length (step s (!b))).2
      (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) w.length)
    rw [List.length_cons, fair_succ, pow_succ]
    cases b <;> simp only [Bool.not_true, Bool.not_false] at h h' <;> linarith only [h, h']

private noncomputable def trialSum (b : ℕ) (s : State) : ℝ :=
  ∑ i ∈ Finset.range b, fair step i alive s

private theorem trialSum_succ (b : ℕ) (s : State) :
    trialSum (b + 1) s = trialSum b s + fair step b alive s := by
  exact Finset.sum_range_succ _ _

private theorem trialSum_bounds (b : ℕ) (s : State) :
    0 ≤ trialSum b s ∧ trialSum b s ≤ b := by
  induction b with
  | zero => simp [trialSum]
  | succ b ih =>
    rw [trialSum_succ, Nat.cast_succ]
    exact ⟨add_nonneg ih.1 (trial_survival_bounds b s).1,
      add_le_add ih.2 (trial_survival_bounds b s).2⟩

private theorem trialSum_drift (b : ℕ) (s : State) :
    (trialSum b (step s false) + trialSum b (step s true)) / 2 +
      (alive s - fair step b alive s) = trialSum b s := by
  induction b with
  | zero => simp [trialSum]
  | succ b ih =>
    rw [trialSum_succ, trialSum_succ, trialSum_succ, fair_succ]
    linarith only [ih]

/-- A bounded nonnegative supermartingale potential with a unit drop on
each nonabsorbed visit to level zero with absolute offset at most B. -/
theorem exists_trial_potential (B : ℕ) :
    ∃ (C : ℝ) (P : State → ℝ), 0 ≤ C ∧ (∀ s, 0 ≤ P s) ∧
      (∀ s, P s ≤ C) ∧
      (∀ s, (P (step s false) + P (step s true)) / 2 ≤ P s) ∧
      (∀ c : ℤ, c ≠ 0 → c.natAbs ≤ B →
        (P (step (0, c) false) + P (step (0, c) true)) / 2 + 1 ≤ P (0, c)) := by
  let b := 3 * B
  have hpow : 0 ≤ (2 : ℝ) ^ b := pow_nonneg (by norm_num) _
  refine ⟨(2 : ℝ) ^ b * b, fun s => (2 : ℝ) ^ b * trialSum b s, ?_, ?_, ?_, ?_, ?_⟩
  · exact mul_nonneg hpow (Nat.cast_nonneg _)
  · intro s
    exact mul_nonneg hpow (trialSum_bounds b s).1
  · intro s
    exact mul_le_mul_of_nonneg_left (trialSum_bounds b s).2 hpow
  · intro s
    have hd := congrArg (fun x : ℝ => (2 : ℝ) ^ b * x) (trialSum_drift b s)
    have hn := mul_nonneg hpow (sub_nonneg.mpr (trial_survival_le b s))
    linarith only [hd, hn]
  · intro c hc hB
    obtain ⟨w, hw, ha⟩ := uniform_absorb_word B c hB
    have hm := absorption_mass_of_word w (0, c) ha
    change w.length = b at hw
    rw [hw] at hm
    have hd := congrArg (fun x : ℝ => (2 : ℝ) ^ b * x) (trialSum_drift b (0, c))
    have hz : alive (0, c) = 1 := by simp [alive, hc]
    rw [hz] at hd
    linarith only [hd, hm]

end Collatz.Pair
