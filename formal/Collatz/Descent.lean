import Collatz.Parity
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Finite descent and first crossings

A rank q stage starts at v ≤ 2^q and looks for the next lower
threshold. The reconstruction data use natural-number inequalities
to avoid rounding when counting sources.
-/

namespace Collatz.Descent

open Finset

def lowerRank (q : ℕ) : ℕ := 127 * q / 128

theorem lowerRank_lt {q : ℕ} (hq : 0 < q) : lowerRank q < q := by
  unfold lowerRank
  omega

theorem rank_cost (q : ℕ) : q + 128 * lowerRank q ≤ 128 * q := by
  unfold lowerRank
  omega

def Near (q n t v s : ℕ) : Prop :=
  3^s * n ≤ 2^t * v ∧
    2^q * (2^t * v) ≤ 2^q * (3^s * n) + 4*(q+1) * (2^t * v)

def badRank (q : ℕ) : Finset ℕ :=
  (Icc 1 (2^q)).filter fun v => 2^(lowerRank q) < shortcut^[q] v

def octave (r : ℕ) : Finset ℕ := Ioc (2^(r-1)) (2^r)

open scoped Classical in
noncomputable def fiber (r q t v : ℕ) : Finset ℕ :=
  (octave r).filter fun n => ∃ s : ℕ, Near q n t v s

def Avoids (R t n : ℕ) : Prop := ∀ i ≤ t, 2^R < shortcut^[i] n

open scoped Classical in
noncomputable def missed (x R : ℕ) : Finset ℕ :=
  (Icc 1 (2^x)).filter (Avoids R (128*x))

end Collatz.Descent
