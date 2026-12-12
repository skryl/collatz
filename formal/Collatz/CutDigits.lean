import Init.Data.Nat.Bitwise.Basic
import Init.Data.Fin.Basic
import Init.TacticsExtra

/-!
# Packed multiplicities of a reflected binary walk

Distinguish levels by blocks of 22 bits. A step replaces the polynomial
of counts by its shift up 17 places plus its shift down 10 places with
all negative levels folded onto zero. The finite checks verify the
recurrence at each level independently of how the table was made.
-/

namespace Collatz.Cut.Tail

def accumulate (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => accumulate f n + f n

def readCell (x h : Nat) : Nat := (x >>> (22*h)) % 4194304

def row : Nat → Nat
  | 0 => 1
  | t+1 => (row t <<< 374) + (row t >>> 220) + accumulate (readCell (row t)) 10

def multiplicity (t h : Nat) : Nat := readCell (row t) h

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
theorem step_rows : ∀ t : Fin 21, ∀ h : Fin 358,
    multiplicity (t.val+1) h.val =
      (if 17 ≤ h.val then multiplicity t.val (h.val-17) else 0) +
      (if h.val = 0 then accumulate (multiplicity t.val) 11 else
        if h.val+10 < 358 then multiplicity t.val (h.val+10) else 0) := by
  decide +kernel

theorem initial_row : ∀ h : Fin 358, multiplicity 0 h.val = (if 0 = h.val then 1 else 0) := by
  decide +kernel

def score (p : Nat) : Nat :=
  accumulate (fun h => multiplicity 21 h * 169^(h*p) * 176^((357-h)*p)) 358

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8000 in
theorem check_one : score 1 * 100000000 ≤ 2^21 * 11661043 * 176^(357*1) := by
  decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8000 in
theorem check_two : score 2 * 100000000 ≤ 2^21 * 5701119 * 176^(357*2) := by
  decide +kernel

end Collatz.Cut.Tail
