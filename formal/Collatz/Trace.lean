import Collatz.Orbit
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Finite inverse trace tests

Only positive odd integers prime to three enter this test. The values
are indexed by depth and target. Each inequality is local, and all
indices used for a given candidate maximum have finite bounds.
-/

namespace Collatz.Trace

def Valid (x : ℕ) : Prop := 0 < x ∧ x % 2 = 1 ∧ x % 3 ≠ 0

def Edge (x y : ℕ) : Prop := ∃ a : ℕ, 0 < a ∧ 3*x + 1 = 2^a * y

structure Test (M : ℕ) where
  W : ℕ → ℕ → ℝ
  c : ℝ
  pos : 0 < c
  floor : ∀ t ≤ M, ∀ x ≤ 16*M + 5, Valid x → c ≤ W t x
  flow : ∀ t < M, ∀ x ≤ M, Valid x → ∀ y ≤ M, Valid y → Edge x y →
    (y : ℝ) * (3 * W t x + (3/16) * c) ≤ (3 * (x : ℝ) + 1) * W (t+1) y

variable {M : ℕ}

noncomputable def Test.ratio (P : Test M) (t x : ℕ) : ℝ :=
  P.W t x / ((x : ℝ) * P.c)

def Pass (M : ℕ) : Prop := ∃ P : Test M, P.W M M ^ 2 ≤ (M : ℝ) * P.c ^ 2

end Collatz.Trace
