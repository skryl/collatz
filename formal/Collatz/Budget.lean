import Collatz.Counts

/-!
# Odd-input budgets and missed windows

A path receives one unit of cost at each odd input before a visit to 1.
A visit at time zero has cost zero. Splitting a window by parity produces
two simultaneous tests, one on an interval and one on a progression of
step three. None of the statements assume that positive orbits converge.
-/

namespace Collatz

/-- A visit to 1 with at most k odd inputs, including a possible visit at time zero. -/
def Budget (k n : ℕ) : Prop :=
  ∃ t, shortcut^[t] n = 1 ∧ oddInputs t n ≤ k

@[simp] theorem budget_one (k : ℕ) : Budget k 1 := ⟨0, rfl, Nat.zero_le _⟩

theorem Budget.reaches {k n : ℕ} (h : Budget k n) : Reaches n := by
  obtain ⟨t, ht, _⟩ := h
  exact (reaches_iff_shortcut n).mpr ⟨t, ht⟩

theorem Budget.mono {k l n : ℕ} (h : Budget k n) (hkl : k ≤ l) : Budget l n := by
  obtain ⟨t, ht, hc⟩ := h
  exact ⟨t, ht, hc.trans hkl⟩

theorem reaches_iff_exists_budget (n : ℕ) : Reaches n ↔ ∃ k, Budget k n := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := (reaches_iff_shortcut n).mp h
    exact ⟨oddInputs t n, t, ht, le_rfl⟩
  · rintro ⟨k, hk⟩
    exact hk.reaches

/-- Split off the first step, keeping the exceptional time-zero visit explicit. -/
theorem budget_step (k n : ℕ) :
    Budget k n ↔ n = 1 ∨ (n % 2 ≤ k ∧ Budget (k - n % 2) (shortcut n)) := by
  constructor
  · rintro ⟨_ | t, ht, hc⟩
    · exact Or.inl ht
    · rw [oddInputs] at hc
      exact Or.inr ⟨by omega, t, ht, by omega⟩
  · rintro (rfl | ⟨he, t, ht, hc⟩)
    · exact budget_one k
    · exact ⟨t + 1, ht, by rw [oddInputs]; omega⟩

@[simp] theorem budget_even (k m : ℕ) : Budget k (2 * m) ↔ Budget k m := by
  rw [budget_step]
  have h : 2 * m ≠ 1 := by omega
  simp [h]

/-- At odd inputs the zero budget allows precisely the starting value 1. -/
@[simp] theorem budget_zero_odd (m : ℕ) : Budget 0 (2 * m + 1) ↔ m = 0 := by
  rw [budget_step]
  have h : (2 * m + 1) % 2 = 1 := by omega
  simp [h]

/-- A positive budget pays for the odd step even at 1, since 2 reaches 1 for free. -/
@[simp] theorem budget_odd (k m : ℕ) :
    Budget (k + 1) (2 * m + 1) ↔ Budget k (3 * m + 2) := by
  by_cases hm : m = 0
  · subst m
    exact iff_of_true (budget_one _) ((budget_even k 1).mpr (budget_one _))
  · have he : (2 * m + 1) % 2 = 1 := by omega
    rw [budget_step]
    simp [hm, he]

/-- The D terms n, n+3, ... all lie outside P. -/
def AvoidsThree (P : ℕ → Prop) (D n : ℕ) : Prop := ∀ i < D, ¬ P (n + 3 * i)

theorem misses_iff_forall_budget (D n : ℕ) :
    Misses D n ↔ ∀ k, Avoids (Budget k) D n := by
  constructor
  · exact fun h _ i hi hb => h i hi hb.reaches
  · intro h i hi hr
    obtain ⟨k, hk⟩ := (reaches_iff_exists_budget _).mp hr
    exact h k i hi hk

/-- Split offsets into even and odd positions, including the empty window. -/
theorem avoids_pairs (P : ℕ → Prop) (D n : ℕ) :
    Avoids P (2 * D) n ↔
      (∀ i < D, ¬ P (n + 2 * i)) ∧ (∀ i < D, ¬ P (n + 2 * i + 1)) := by
  constructor
  · intro h
    refine ⟨fun i hi => h (2 * i) (by omega), ?_⟩
    intro i hi
    rw [Nat.add_assoc]
    exact h (2 * i + 1) (by omega)
  · rintro ⟨he, ho⟩ i hi
    by_cases hp : i % 2 = 0
    · rw [show n + i = n + 2 * (i / 2) by omega]
      exact he (i / 2) (by omega)
    · rw [show n + i = n + 2 * (i / 2) + 1 by omega]
      exact ho (i / 2) (by omega)

/-- A window starting at an even integer has even branch starting at m. -/
theorem avoids_even_start {P Q R : ℕ → Prop}
    (he : ∀ m, P (2 * m) ↔ Q m) (ho : ∀ m, P (2 * m + 1) ↔ R (3 * m + 2))
    (D m : ℕ) :
    Avoids P (2 * D) (2 * m) ↔ Avoids Q D m ∧ AvoidsThree R D (3 * m + 2) := by
  rw [avoids_pairs]
  unfold Avoids AvoidsThree
  simp_rw [← Nat.mul_add, he, ho, Nat.mul_add,
    show ∀ i, 3 * m + 3 * i + 2 = 3 * m + 2 + 3 * i from fun i => by omega]

/-- An odd starting anchor shifts only the even branch by one. -/
theorem avoids_odd_start {P Q R : ℕ → Prop}
    (he : ∀ m, P (2 * m) ↔ Q m) (ho : ∀ m, P (2 * m + 1) ↔ R (3 * m + 2))
    (D m : ℕ) :
    Avoids P (2 * D) (2 * m + 1) ↔
      Avoids Q D (m + 1) ∧ AvoidsThree R D (3 * m + 2) := by
  rw [avoids_pairs, and_comm]
  unfold Avoids AvoidsThree
  have h₁ (i : ℕ) : 2 * m + 1 + 2 * i + 1 = 2 * (m + 1 + i) := by omega
  have h₂ (i : ℕ) : 2 * m + 1 + 2 * i = 2 * (m + i) + 1 := by omega
  have h₃ (i : ℕ) : 3 * (m + i) + 2 = 3 * m + 2 + 3 * i := by omega
  simp_rw [h₁, h₂, he, ho, h₃]

/-- Both branches must miss. Only the step-three branch uses a unit of budget. -/
theorem avoids_budget_even (k D m : ℕ) :
    Avoids (Budget (k + 1)) (2 * D) (2 * m) ↔
      Avoids (Budget (k + 1)) D m ∧ AvoidsThree (Budget k) D (3 * m + 2) :=
  avoids_even_start (budget_even _) (budget_odd k) D m

theorem avoids_budget_odd (k D m : ℕ) :
    Avoids (Budget (k + 1)) (2 * D) (2 * m + 1) ↔
      Avoids (Budget (k + 1)) D (m + 1) ∧ AvoidsThree (Budget k) D (3 * m + 2) :=
  avoids_odd_start (budget_even _) (budget_odd k) D m

/-- At budget zero an odd input in the window is eligible only if it equals 1. -/
private theorem zero_odd_image (m : ℕ) :
    Budget 0 (2 * m + 1) ↔ 3 * m + 2 = 2 := by
  rw [budget_zero_odd]
  omega

theorem avoids_budget_zero_even (D m : ℕ) :
    Avoids (Budget 0) (2 * D) (2 * m) ↔
      Avoids (Budget 0) D m ∧ AvoidsThree (fun n => n = 2) D (3 * m + 2) :=
  avoids_even_start (budget_even _) zero_odd_image D m

theorem avoids_budget_zero_odd (D m : ℕ) :
    Avoids (Budget 0) (2 * D) (2 * m + 1) ↔
      Avoids (Budget 0) D (m + 1) ∧ AvoidsThree (fun n => n = 2) D (3 * m + 2) :=
  avoids_odd_start (budget_even _) zero_odd_image D m

private theorem reaches_even_branch (m : ℕ) : Reaches (2 * m) ↔ Reaches m := by
  simpa using (reaches_shortcut (2 * m)).symm

private theorem reaches_odd_branch (m : ℕ) : Reaches (2 * m + 1) ↔ Reaches (3 * m + 2) := by
  simpa using (reaches_shortcut (2 * m + 1)).symm

/-- The same two exact recurrences for eventual visits, without a budget. -/
theorem misses_even (D m : ℕ) :
    Misses (2 * D) (2 * m) ↔ Misses D m ∧ AvoidsThree Reaches D (3 * m + 2) :=
  avoids_even_start reaches_even_branch reaches_odd_branch D m

theorem misses_odd (D m : ℕ) :
    Misses (2 * D) (2 * m + 1) ↔ Misses D (m + 1) ∧ AvoidsThree Reaches D (3 * m + 2) :=
  avoids_odd_start reaches_even_branch reaches_odd_branch D m

/-! ### Boundary checks -/

-- No odd input is charged at the initial visit to 1.
example : Budget 0 1 := budget_one 0

-- The shortcut path 3, 5, 8, 4, 2, 1 uses exactly two odd inputs.
example : Budget 2 3 := ⟨5, rfl, le_rfl⟩
example : ¬ Budget 1 3 := by
  intro h
  have h' : Budget 0 (2 * 2 + 1) := (budget_odd 0 1).mp h
  exact (by decide : (2 : ℕ) ≠ 0) ((budget_zero_odd 2).mp h')

-- The empty window is always a miss.
example (n k : ℕ) : Avoids (Budget k) 0 n := fun _ h => by omega

-- The window [5,7) contains no power of two.
example : Avoids (Budget 0) 2 5 := by
  apply (avoids_budget_zero_odd 1 2).mpr
  constructor
  · intro i hi h
    have hi' : i = 0 := by omega
    subst i
    exact (by decide : (1 : ℕ) ≠ 0) ((budget_zero_odd 1).mp h)
  · intro i hi
    omega

-- A window containing 1 cannot miss, even when the odd budget is zero.
example : ¬ Avoids (Budget 0) 2 1 :=
  fun h => h 0 (by decide) (budget_one 0)

end Collatz
