import Collatz.BinaryPrefix

/-!
# A six-digit test for three affine inputs

Take the middle input as variable y. Write the other two inputs
as ay+c and by+d, modulo 64. The multipliers are 1 or 3 modulo 8.
Suppose the first input has parity opposite to the middle one.
Unless the last form equals y modulo 32, there is a choice of y
and of one of the first six positions where both parities differ
from the middle parity. The check lifts one binary digit at a time.
-/
namespace Collatz

structure ParityCell where
  a : Nat
  c : Nat
  b : Nat
  d : Nat
  deriving Repr, DecidableEq

def ParityCell.hit (s : ParityCell) (t y : Nat) : Bool :=
  let bit := digitEnd t y % 2
  (digitEnd t (s.a*y+s.c) % 2 != bit) && (digitEnd t (s.b*y+s.d) % 2 != bit)

def ParityCell.found (s : ParityCell) (t : Nat) : Bool :=
  (List.range (2^t)).any (s.hit t)

def parityCells (a c b d : List Nat) : List ParityCell :=
  a.flatMap fun x => c.flatMap fun y => b.flatMap fun z => d.map fun w => ⟨x,y,z,w⟩

def ParityCell.lifts (s : ParityCell) (m : Nat) :=
  parityCells [s.a,s.a+m] [s.c,s.c+m] [s.b,s.b+m] [s.d,s.d+m]

def ParityCell.test : Nat → Nat → ParityCell → Bool
  | 0, t, s => (s.b%32==1 && s.d%32==0) || s.found t
  | k+1, t, s => s.found t || (s.lifts (2^(t+1))).all (test k (t+1))

def parityRoots := parityCells [1,3] [1,3,5,7] [1,3] [0,2,4,6]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 30000 in
theorem parity_table : parityRoots.all (ParityCell.test 3 2) = true := by
  decide +kernel

end Collatz
