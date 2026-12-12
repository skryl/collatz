import Collatz.Budget

/-!
# A finite checker for odd-input budgets

At any input above 1 the integer potential `n.log2 + 2 * k` decreases
strictly when we take one shortcut step and pay its odd-input cost.
Thus the checker only needs logarithmically many steps in the input
and linearly many in the allowed budget.  Window checks use all offsets
through D−1, even when the resulting start exceeds the sample cutoff.
-/

namespace Collatz

/-- Simulate at most t shortcut steps, stopping as soon as the target is reached
or the next odd step is unaffordable. Input zero is a fixed point. -/
def runBudget : ℕ → ℕ → ℕ → Bool
  | 0, _, n => n == 1
  | t + 1, k, n =>
      if n < 2 then n == 1
      else if n % 2 ≤ k then runBudget t (k - n % 2) (shortcut n)
      else false

@[simp] theorem not_budget_zero (k : ℕ) : ¬ Budget k 0 := by
  have hz (t : ℕ) : shortcut^[t] 0 = 0 := by
    induction t with
    | zero => rfl
    | succ t ih => rw [Function.iterate_succ_apply', ih]; rfl
  rintro ⟨t, ht, _⟩
  rw [hz] at ht
  omega

/-- The potential drops by at least one. Even inputs halve, and an odd
shortcut multiplies by at most two while consuming one unit of budget. -/
theorem budget_potential_drop {k n : ℕ} (hn : 2 ≤ n) (hk : n % 2 ≤ k) :
    (shortcut n).log2 + 2 * (k - n % 2) < n.log2 + 2 * k := by
  by_cases he : n % 2 = 0
  · rw [show shortcut n = n / 2 by simp [shortcut, he], Nat.log2_def n, ite_eq_left hn]
    omega
  · have hp : shortcut n ≠ 0 := Nat.ne_of_gt (shortcut_pos (by omega))
    have hd : shortcut n ≤ 2 * n := by
      unfold shortcut
      split <;> omega
    have hl : (shortcut n).log2 ≤ (2 * n).log2 :=
      (Nat.le_log2 (by omega)).mpr ((Nat.log2_self_le hp).trans hd)
    rw [Nat.log2_two_mul (by omega)] at hl
    omega

theorem runBudget_correct (t k n : ℕ) (hf : n.log2 + 2 * k ≤ t) :
    runBudget t k n = true ↔ Budget k n := by
  induction t generalizing n k with
  | zero =>
    have hn : n < 2 := by
      by_contra! hn
      rw [Nat.log2_def n, ite_eq_left hn] at hf
      omega
    have : n = 0 ∨ n = 1 := by omega
    rcases this with rfl | rfl <;> simp [runBudget]
  | succ t ih =>
    by_cases hn : n < 2
    · have : n = 0 ∨ n = 1 := by omega
      rcases this with rfl | rfl <;> simp [runBudget]
    · rw [runBudget, ite_eq_right hn, budget_step]
      by_cases hk : n % 2 ≤ k
      · have hdrop := budget_potential_drop (by omega : 2 ≤ n) hk
        rw [ite_eq_left hk, ih _ _ (by omega)]
        simp [hk, show n ≠ 1 by omega]
      · simp [hk, show n ≠ 1 by omega]

/-- Decide whether n reaches 1 using at most k odd inputs. -/
def checkBudget (k n : ℕ) : Bool := runBudget (n.log2 + 2 * k) k n

@[simp] theorem checkBudget_eq_true (k n : ℕ) : checkBudget k n = true ↔ Budget k n :=
  runBudget_correct _ _ _ le_rfl

instance (k n : ℕ) : Decidable (Budget k n) :=
  decidable_of_iff _ (checkBudget_eq_true k n)

/-- All D offsets, including the portion beyond the last sampled anchor. -/
def checkAvoidsBudget (k D n : ℕ) : Bool :=
  (List.range D).all (fun i => !checkBudget k (n + i))

@[simp] theorem checkAvoidsBudget_eq_true (k D n : ℕ) :
    checkAvoidsBudget k D n = true ↔ Avoids (Budget k) D n := by
  simp [checkAvoidsBudget, Avoids, List.all_eq_true, Bool.eq_false_iff]

instance (k D n : ℕ) : Decidable (Avoids (Budget k) D n) :=
  decidable_of_iff _ (checkAvoidsBudget_eq_true k D n)

/-- Count the budgeted misses with anchors from 1 through X. -/
def budgetMissCount (k D X : ℕ) : ℕ :=
  (List.range X).countP (fun i => checkAvoidsBudget k D (i + 1))

theorem budgetMissCount_eq_count (k D X : ℕ) :
    budgetMissCount k D X = count (Avoids (Budget k) D) X := by
  rw [budgetMissCount, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  apply Finset.card_bij (fun i _ => i + 1)
  · intro i hi
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range,
      checkAvoidsBudget_eq_true] at hi
    exact mem_anchors.mpr ⟨by omega, by omega, hi.2⟩
  · intro i _ j _ h
    omega
  · intro n hn
    obtain ⟨hl, hu, hp⟩ := mem_anchors.mp hn
    refine ⟨n - 1, ?_, by omega⟩
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range,
      checkAvoidsBudget_eq_true, Nat.sub_add_cancel hl]
    exact ⟨by omega, hp⟩

/-- Every true miss is a miss at every finite odd-input budget. -/
theorem misses_le_budgetMissCount (k D X : ℕ) :
    count (Misses D) X ≤ budgetMissCount k D X := by
  rw [budgetMissCount_eq_count]
  exact count_mono fun n _ _ h => (misses_iff_forall_budget D n).mp h k

/-! ### Kernel-checked boundary cases and finite counts -/

example : ¬ Budget 30 0 := by decide
example : Budget 0 1 := by decide
example : Budget 0 1024 := by decide
example : Budget 2 3 ∧ ¬ Budget 1 3 := by decide
example : Avoids (Budget 0) 2 5 := by decide
example : ¬ Avoids (Budget 0) 2 7 := by decide
example : budgetMissCount 0 0 8 = 8 := by decide
example : budgetMissCount 0 2 7 = 2 := by decide
example : count (Avoids (Budget 1) 2) 16 = 5 := by
  rw [← budgetMissCount_eq_count]
  decide
example : count (Misses 3) 32 ≤ 4 := by
  exact (misses_le_budgetMissCount 2 3 32).trans (by decide)

/-- Every accepting run carries a shortcut witness within its stated horizon. -/
theorem runBudget_witness {t k n : ℕ} (h : runBudget t k n = true) :
    ∃ s ≤ t, shortcut^[s] n = 1 ∧ oddInputs s n ≤ k := by
  induction t generalizing k n with
  | zero =>
    simp only [runBudget, beq_iff_eq] at h
    exact ⟨0, le_rfl, h, Nat.zero_le _⟩
  | succ t ih =>
    rw [runBudget] at h
    split at h
    · exact ⟨0, Nat.zero_le _, (beq_iff_eq.mp h), Nat.zero_le _⟩
    · split at h
      · obtain ⟨s, hs, hit, cost⟩ := ih h
        exact ⟨s + 1, by omega, hit, by rw [oddInputs]; omega⟩
      · contradiction

/-- The odd-input constraint itself implies a finite time horizon for a witness. -/
theorem budget_iff_bounded (k n : ℕ) :
    Budget k n ↔ ∃ s ≤ n.log2 + 2 * k, shortcut^[s] n = 1 ∧ oddInputs s n ≤ k := by
  constructor
  · intro h
    exact runBudget_witness ((checkBudget_eq_true k n).mpr h)
  · rintro ⟨s, _, hit, cost⟩
    exact ⟨s, hit, cost⟩

/-- A concrete certified count can only decrease when the budget grows. -/
theorem budgetMissCount_antitone {k l : ℕ} (h : k ≤ l) (D X : ℕ) :
    budgetMissCount l D X ≤ budgetMissCount k D X := by
  rw [budgetMissCount_eq_count, budgetMissCount_eq_count]
  exact count_mono fun _ _ _ hm i hi hb => hm i hi (hb.mono h)

/-- At a fixed sample size one finite budget always captures all eventual hits
relevant to the sample. This gives no bound uniform in the sample size. -/
theorem exists_exact_budget (D X : ℕ) :
    ∃ k, ∀ l ≥ k, budgetMissCount l D X = count (Misses D) X := by
  have aux (Y : ℕ) : ∃ k, ∀ n ≤ Y, Reaches n → Budget k n := by
    induction Y with
    | zero =>
      refine ⟨0, ?_⟩
      intro n hn hr
      obtain ⟨j, hj⟩ := (reaches_iff_exists_budget n).mp hr
      exact False.elim (not_budget_zero j ((show n = 0 by omega) ▸ hj))
    | succ Y ih =>
      obtain ⟨k, hk⟩ := ih
      by_cases h : Reaches (Y + 1)
      · obtain ⟨j, hj⟩ := (reaches_iff_exists_budget _).mp h
        refine ⟨max k j, ?_⟩
        intro n hn hr
        rcases Nat.eq_or_lt_of_le hn with he | hl
        · subst n
          exact hj.mono (le_max_right _ _)
        · exact (hk n (by omega) hr).mono (le_max_left _ _)
      · refine ⟨k, ?_⟩
        intro n hn hr
        have hne : n ≠ Y + 1 := fun he => h (he ▸ hr)
        exact hk n (by omega) hr
  obtain ⟨k, hk⟩ := aux (X + D)
  refine ⟨k, ?_⟩
  intro l hl
  apply Nat.le_antisymm _ (misses_le_budgetMissCount l D X)
  rw [budgetMissCount_eq_count]
  exact count_mono fun n _ hn hm i hi hr => hm i hi ((hk (n + i) (by omega) hr).mono hl)

theorem finite_misses_64 : count (Avoids (Budget 3) 4) 64 = 12 := by
  rw [← budgetMissCount_eq_count]
  decide

theorem no_misses_100 : count (Misses 5) 100 = 0 := by
  have h : budgetMissCount 7 5 100 = 0 := by decide
  exact Nat.eq_zero_of_le_zero (h ▸ misses_le_budgetMissCount 7 5 100)

end Collatz
