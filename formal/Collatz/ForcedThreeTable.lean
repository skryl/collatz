import Collatz.ForcedThreeDef

/-!
# Finite integer table for three extra bits
A row bounds the two inverse envelopes by a pair of integers and the
current cost by an exponent. All three bounds can be scaled together by
a power of two. A full table of 131 steps costs at most 215 bits.
-/

namespace Collatz.Carry.Forced.Three

/-- Error bounds `a` and `b`, and logarithm of the bound on the binary mass. -/
structure Row where
  a : ℕ
  b : ℕ
  k : ℕ

def start : Row := ⟨16, 16, 0⟩

def Row.next (r : Row) : Row :=
  let u := 2^r.k
  let x := max (3*r.a + 2*u) (3*r.b + 4*u)
  if 64*u ≤ x then ⟨x, 3*r.a + 2*u, r.k + 2⟩
  else ⟨3*r.a + 2*u, 3*r.a + u, r.k + 1⟩

def row : ℕ → Row
  | 0 => start
  | i+1 => (row i).next

def Valid (r : Row) : Prop :=
  16*2^r.k ≤ r.a ∧ r.a < 40*2^r.k ∧ r.a ≤ 2*r.b ∧ r.b ≤ r.a

def Reset (r : Row) : Prop :=
  r.a ≤ 16 * 2^215 ∧ r.b ≤ 16 * 2^215 ∧ r.k ≤ 215

instance (r : Row) : Decidable (Valid r) := by unfold Valid; infer_instance
instance (r : Row) : Decidable (Reset r) := by unfold Reset; infer_instance

private def check : ℕ → Row → ℕ → Bool
  | 0, r, _ => decide (Reset r)
  | d+1, r, i => decide (Valid r ∧ 131*r.k ≤ 131+215*i) && check d r.next (i+1)

set_option maxRecDepth 4096 in
private theorem checked : check 131 start 0 = true := by decide +kernel

private theorem sound (d i : ℕ) (h : check d (row i) i = true) :
    (∀ j : ℕ, i ≤ j → j < i+d → Valid (row j) ∧ 131*(row j).k ≤ 131+215*j)
    ∧ Reset (row (i+d)) := by
  induction d generalizing i with
  | zero =>
    simp only [check, decide_eq_true_eq] at h
    exact ⟨fun j hj hj' => by omega, h⟩
  | succ d ih =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hs, hr⟩ := ih (i+1) h.2
    refine ⟨fun j hj hj' => ?_, by rwa [show i+d.succ=i+1+d by omega]⟩
    rcases hj.eq_or_lt with rfl | hij
    · exact h.1
    · exact hs j hij (by omega)

/-- All proper prefixes of the table satisfy the required bounds. -/
theorem checked_prefix (i : ℕ) (hi : i < 131) :
    Valid (row i) ∧ 131*(row i).k ≤ 131+215*i :=
  (sound 131 0 checked).1 i (Nat.zero_le _) hi

/-- The last row is dominated by the initial row scaled by `2^215`. -/
theorem restart : Reset (row 131) := (sound 131 0 checked).2

end Collatz.Carry.Forced.Three
