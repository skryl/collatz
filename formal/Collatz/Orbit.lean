import CollatzPosDens.Definitions

/-!
# The two Collatz maps

We use the ordinary map `collatz` from the density theorem.  The shortcut
map executes an extra halving on odd inputs.  Neither iteration stops at 1.
The target is the existence of a visit, including at time zero.
-/

namespace Collatz

/-- The statement to be proved, with the ordinary map and no bound on time. -/
def Conjecture : Prop :=
  ∀ n : ℕ, 0 < n → ∃ k : ℕ, collatz^[k] n = 1

def Reaches (n : ℕ) : Prop := ∃ k : ℕ, collatz^[k] n = 1

def Fails (n : ℕ) : Prop := ¬ Reaches n

def shortcut (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

@[simp] theorem reaches_one : Reaches 1 := ⟨0, rfl⟩

theorem reaches_of_iterate {n k : ℕ} (h : Reaches (collatz^[k] n)) : Reaches n := by
  obtain ⟨l, hl⟩ := h
  exact ⟨l + k, by rw [Function.iterate_add_apply, hl]⟩

theorem reaches_collatz (n : ℕ) : Reaches (collatz n) ↔ Reaches n := by
  constructor
  · exact fun h => reaches_of_iterate (k := 1) h
  · rintro ⟨_ | k, hk⟩
    · change n = 1 at hk
      subst n
      exact ⟨2, rfl⟩
    · exact ⟨k, hk⟩

@[simp] theorem shortcut_even (m : ℕ) : shortcut (2 * m) = m := by
  simp [shortcut]

@[simp] theorem shortcut_odd (m : ℕ) : shortcut (2 * m + 1) = 3 * m + 2 := by
  unfold shortcut
  split <;> omega

theorem shortcut_pos {n : ℕ} (hn : 0 < n) : 0 < shortcut n := by
  unfold shortcut
  split <;> omega

theorem shortcut_eq_two_steps {n : ℕ} (hn : n % 2 ≠ 0) :
    shortcut n = collatz (collatz n) := by
  unfold shortcut collatz
  split <;> split <;> omega

theorem reaches_shortcut (n : ℕ) : Reaches (shortcut n) ↔ Reaches n := by
  by_cases he : n % 2 = 0
  · have h : shortcut n = collatz n := by simp [shortcut, collatz, he]
    rw [h, reaches_collatz]
  · rw [shortcut_eq_two_steps he, reaches_collatz, reaches_collatz]

theorem reaches_shortcut_iterate (k n : ℕ) :
    Reaches (shortcut^[k] n) ↔ Reaches n := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', reaches_shortcut, ih]

theorem reaches_iff_shortcut (n : ℕ) :
    Reaches n ↔ ∃ k : ℕ, shortcut^[k] n = 1 := by
  constructor
  · rintro ⟨k, hk⟩
    induction k using Nat.strong_induction_on generalizing n with
    | h k ih =>
      cases k with
      | zero => exact ⟨0, hk⟩
      | succ k =>
        obtain ⟨t, ht⟩ : ∃ t, shortcut^[t] (shortcut n) = 1 := by
          by_cases he : n % 2 = 0
          · have h : shortcut n = collatz n := by simp [shortcut, collatz, he]
            rw [h]
            exact ih k (by omega) _ hk
          · rw [shortcut_eq_two_steps he]
            cases k with
            | zero =>
              change collatz n = 1 at hk
              simp only [collatz, ite_eq_right he] at hk
              omega
            | succ k => exact ih k (by omega) _ hk
        exact ⟨t + 1, ht⟩
  · rintro ⟨k, hk⟩
    exact (reaches_shortcut_iterate k n).mp (hk.symm ▸ reaches_one)

theorem fails_shortcut_iterate (k n : ℕ) :
    Fails (shortcut^[k] n) ↔ Fails n :=
  not_congr (reaches_shortcut_iterate k n)

/-- A failing positive orbit contains a failing target prime to three. -/
theorem exists_failure_target {n : ℕ} (hn : 0 < n) (hf : Fails n) :
    ∃ t : ℕ, 0 < t ∧ ¬ 3 ∣ t ∧ Fails t ∧ ∃ k, collatz^[k] n = t := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hc : Fails (collatz n) := fun he => hf ((reaches_collatz n).mp he)
    by_cases he : n % 2 = 0
    · simp only [collatz, ite_eq_left he] at hc
      obtain ⟨t, ht, h3, hf, k, hk⟩ := ih (n / 2) (by omega) (by omega) hc
      refine ⟨t, ht, h3, hf, k + 1, ?_⟩
      rw [Function.iterate_succ_apply, show collatz n = n / 2 by simp [collatz, he], hk]
    · simp only [collatz, ite_eq_right he] at hc
      exact ⟨3 * n + 1, by omega, by omega, hc, 1, by simp [collatz, he]⟩

/-- A variable-time descent below every n > 1 proves the conjecture. -/
theorem conjecture_of_descent
    (descend : ∀ n : ℕ, 1 < n → ∃ k, 0 < k ∧ shortcut^[k] n < n) :
    Conjecture := by
  intro n hn
  change Reaches n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases he : n = 1
    · exact he.symm ▸ reaches_one
    obtain ⟨k, hpos, hk⟩ := descend n (by omega)
    apply (reaches_shortcut_iterate k n).mp
    apply ih _ hk
    clear hk hpos
    induction k with
    | zero => exact hn
    | succ k h => rw [Function.iterate_succ_apply']; exact shortcut_pos h

/-- Number of odd inputs in the first t shortcut steps from n. -/
def oddInputs : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t + 1, n => oddInputs t (shortcut n) + n % 2

end Collatz
