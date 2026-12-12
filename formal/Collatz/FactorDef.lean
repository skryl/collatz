import Collatz.SharpPade

/-!
# Common divisors of symmetric Padé coefficients at variable scales

The first two parameters specify the total degree and the index,
both to be multiplied by the scale. The four remaining parameters
encode a rational gain J/D with a correction for rounding and
polynomial losses.
-/

namespace Collatz.Barrier.Strong.Factor

def HasFactorAt (N K H A D J S L : ℕ) : Prop :=
  ∀ {l j : ℕ}, D*(N*j + L*(K + S*l)) ≤ N*J*l →
    ∃ F : ℕ, 2^j ≤ F ∧ F.Coprime 3 ∧ F ∣ Pade.mainPart (H*l) (A*l) (A*l) ∧
      F ∣ Pade.remainder (H*l) (A*l) (A*l)

abbrev HasFactor := HasFactorAt 20000 300000

abbrev LargeFactor := HasFactorAt 100000000 2700000000

end Collatz.Barrier.Strong.Factor
