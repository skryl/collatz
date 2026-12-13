import Std

/-!
We work with the shortcut map. A single shortcut consumes one parity bit.
Both clocks are defined at zero to simplify residue computations. The conjectures
are about positive starts only.
-/
namespace Collatz

def ordinary (n : Nat) : Nat := if n % 2 = 0 then n / 2 else 3 * n + 1

def step (n : Nat) : Nat := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

def run (f : Nat → Nat) (n : Nat) : Nat → Nat
  | 0 => n
  | k + 1 => f (run f n k)

abbrev orbit := run step

def Conjecture : Prop := ∀ n : Nat, 0 < n → ∃ k, run ordinary n k = 1

theorem run_add (f : Nat → Nat) (n j k : Nat) :
    run f n (j+k) = run f (run f n j) k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg f ih

theorem run_first (f : Nat → Nat) (n k : Nat) :
    run f n (k+1) = run f (f n) k := by
  rw [Nat.add_comm, run_add]
  rfl

theorem step_pos {n : Nat} (h : 0 < n) : 0 < step n := by
  unfold step
  split <;> omega

theorem orbit_pos {n : Nat} (h : 0 < n) (k : Nat) : 0 < orbit n k := by
  induction k with
  | zero => exact h
  | succ k ih => exact step_pos ih

theorem orbit_ordinary (n k : Nat) : ∃ t, run ordinary n t = orbit n k := by
  induction k with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    by_cases h : orbit n k % 2 = 0
    · exact ⟨t+1, by simp [orbit, run, ht, ordinary, step, h]⟩
    · refine ⟨t+2, ?_⟩
      change ordinary (ordinary (run ordinary n t)) = step (orbit n k)
      rw [ht]
      have e : (3 * orbit n k + 1) % 2 = 0 := by omega
      simp [ordinary, step, h, e]

theorem ordinary_hits {n k : Nat} (h : run ordinary n k = 1) :
    ∃ t, orbit n t = 1 := by
  induction k using Nat.strongRecOn generalizing n with
  | ind k ih =>
    cases k with
    | zero => exact ⟨0, h⟩
    | succ k =>
      rw [run_first] at h
      suffices ∃ t, orbit (step n) t = 1 by
        obtain ⟨t, ht⟩ := this
        exact ⟨t+1, by rw [orbit, run_first]; exact ht⟩
      by_cases hn : n % 2 = 0
      · rw [show step n = ordinary n by simp [step, ordinary, hn]]
        exact ih k (by omega) h
      · cases k with
        | zero =>
          simp [ordinary, hn, run] at h
          omega
        | succ k =>
          rw [run_first] at h
          have e : (3*n+1) % 2 = 0 := by omega
          rw [show step n = ordinary (ordinary n) by simp [ordinary, step, hn, e]]
          exact ih k (by omega) h

/-- Descent may take a different amount of time for each input. -/
theorem conjecture_iff_descent :
    Conjecture ↔ ∀ n : Nat, 1 < n → ∃ k, orbit n k < n := by
  constructor
  · intro h n hn
    obtain ⟨k, hk⟩ := h n (by omega)
    obtain ⟨t, ht⟩ := ordinary_hits hk
    exact ⟨t, ht ▸ hn⟩
  · intro h n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      by_cases e : n = 1
      · exact ⟨0, e⟩
      obtain ⟨k, hk⟩ := h n (by omega)
      obtain ⟨t, ht⟩ := ih _ hk (orbit_pos hn k)
      obtain ⟨j, hj⟩ := orbit_ordinary n k
      exact ⟨j+t, by rw [run_add, hj, ht]⟩

end Collatz
