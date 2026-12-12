import Collatz.DescentLanding
import Mathlib.Algebra.BigOperators.Field

/-!
# Averages up to a deadline

For arithmetic decompositions we use the half-open sample [0,N).
The loss is set to zero at zero. The final estimates return to
positive starts and inclusive endpoints.
-/

namespace Collatz.Passage

open Finset
open scoped Classical

noncomputable def avg (N : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ i ∈ range N, f i) / N

noncomputable def loss (R : ℕ) (A : Finset ℕ) (s n : ℕ) : ℝ :=
  if 0 < n ∧ Descent.Rejected R A s n then 1 else 0

theorem loss_bound (R : ℕ) (A : Finset ℕ) (s n : ℕ) :
    loss R A s n ∈ Set.Icc (0:ℝ) 1 := by
  simp only [loss]
  split <;> simp

theorem avg_bound (N : ℕ) (f : ℕ → ℝ) (hf : ∀ n, f n ∈ Set.Icc (0:ℝ) 1) :
    avg N f ∈ Set.Icc (0:ℝ) 1 := by
  unfold avg
  by_cases hz : N = 0
  · simp [hz]
  have hp : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hz
  exact ⟨div_nonneg (sum_nonneg fun n _ => (hf n).1) hp.le, (div_le_one hp).mpr
    ((sum_le_sum fun n _ => (hf n).2).trans_eq (by simp))⟩

end Collatz.Passage
