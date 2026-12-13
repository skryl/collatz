import Collatz.Barrier

namespace Collatz

/-- Every refinement of the residue a modulo q by extra base-three
digits contains a vertex satisfying P at any prescribed budget. -/
def Fiber (P : Nat → Nat → Prop) (q a : Nat) : Prop :=
  ∀ k r B : Nat, r % q = a % q → ∃ y, 0 < y ∧ P B y ∧ y % (q * 3^k) = r % (q * 3^k)

end Collatz
