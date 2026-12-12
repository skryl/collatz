import Collatz.Passage
import Mathlib.Tactic.FieldSimp

/-!
# Functions invariant above a fixed threshold

The averaging interval starts at zero. Changing to positive inputs
only affects its endpoints.
-/

namespace Collatz.Mean

open Finset Collatz.Passage

structure Label (B : ℕ) (f : ℕ → ℝ) : Prop where
  bound : ∀ n, f n ∈ Set.Icc (0:ℝ) 1
  step : ∀ n, B ≤ n → f (shortcut n) = f n

theorem Label.comp {B : ℕ} {f : ℕ → ℝ} (hf : Label B f) :
    Label B (fun n => 1 - f n) := by
  refine ⟨fun n => ?_, fun n hn => by rw [hf.step _ hn]⟩
  obtain ⟨hl,hu⟩ := hf.bound n
  exact ⟨by linarith, by linarith⟩

theorem Label.avg {B : ℕ} {f : ℕ → ℝ} (hf : Label B f) (N : ℕ) :
    Passage.avg N f ∈ Set.Icc (0:ℝ) 1 :=
  avg_bound _ _ hf.bound

theorem Label.iterate {B : ℕ} {f : ℕ → ℝ} (hf : Label B f) (t n : ℕ)
    (hn : B*2^t ≤ n) : f (shortcut^[t] n) = f n := by
  induction t generalizing n with
  | zero => rfl
  | succ t ih =>
    have hu : n ≤ 2 * shortcut n := by unfold shortcut; split <;> omega
    rw [pow_succ, ← mul_assoc] at hn
    rw [Function.iterate_succ_apply, ih _ (by omega)]
    exact hf.step _ ((Nat.le_mul_of_pos_right B (Nat.two_pow_pos t)).trans (by omega))

end Collatz.Mean
