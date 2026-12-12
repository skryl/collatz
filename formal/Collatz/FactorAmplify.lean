import Collatz.ZPadeWeight
import Collatz.FactorDef
import Collatz.BarrierSlide

/-!
# Factorial-quotient certificates for charged sliding

A single common-divisor hypothesis gives both scaled estimates for
the split obstruction. The slope of the exponent is a rational J/D,
with a linear correction for the cost of the factorial estimate.
-/

namespace Collatz.Barrier.Strong.Factor

open Pade

theorem amplify {P a c u v H : ℕ}
    (N K H₀ A p T M E w D J S L : ℕ)
    (hn : 0 < A ∧ A+A < H₀ ∧ 0 < w ∧ 0 < D ∧ 0 < N)
    (hp : H₀-A = p) (hs : (-1:ℤ)^A = -1)
    (ht : 3^(4*p) ≤ 2^T)
    (hM : 2^M * (13^(A+A) * 8^A * 110^(H₀)) ≤
      9^p * (7^A*6^A * 104^(H₀)))
    (hE : 2^E * (w+1+8)^(H₀) ≤ 8^p * ((w+1)^A*w^A))
    (hJ : HasFactorAt N K H₀ A D J S L)
    (hk : 0 < min (a/(3*p)) (c/(2*p))) (hH : H ≤ P+10)
    (hscale : ∀ l : ℕ, l ≤ min (a/(3*p)) (c/(2*p)) → min (a/(3*p)) (c/(2*p)) ≤ l+1 →
      3*(p*l) ≤ a ∧ 2*(p*l) ≤ c ∧ (a ≤ 3*(p*l)+T ∨ c ≤ 2*(p*l)+4*p) ∧
      D*(L*(K+S*l)) ≤ N*J*l ∧
      D*(N*(H+2)+L*(K+S*l)) ≤ N*J*l+(M*l)*(D*N) ∧
      D*(N*(T+P+13)+L*(K+S*l)) ≤ N*J*l+(E*l)*(D*N))
    (hu : u ≤ 2^(P+10)) (hv : v ≤ 2^(P+10)) (hd : (2:ℕ)^a*u ≠ 3^c*v) :
    2^H < Nat.dist (2^a*u) (3^c*v) := by
  obtain ⟨hA,hB,hw,hD,hN⟩ := hn
  refine split_obstruction (H₀) A A p p T (4*p) M E H _ (by omega)
    hp hp hs (Nat.pow_le_pow_left (by decide) _) ht
    (main_all (A := 7) (B := 6) (by decide) (by decide) hM)
    (rem_all hw hE) hk hH ?_ hu hv hd
  intro l hle hge
  obtain ⟨ha,hc,hh,hj,hm,he⟩ := hscale l hle hge
  let j := (N*J*l-D*(L*(K+S*l)))/(D*N)
  have hp : 0 < D*N := by positivity
  have hj' : D*(N*j + L*(K + S*l)) ≤ N*J*l := by
    have := Nat.div_mul_le_self (N*J*l-D*(L*(K+S*l))) (D*N)
    rw [Nat.mul_add,← Nat.mul_assoc, Nat.mul_comm (D*N) j]
    unfold j
    omega
  obtain ⟨G,hpow,hcop,hX,hW⟩ := hJ hj'
  have paid (b e : ℕ) (h : D*(N*b+L*(K+S*l)) ≤
      N*J*l+e*(D*N)) : b ≤ e+j := by
    have hh : b-e ≤ j := by
      apply (Nat.le_div_iff_mul_le hp).mpr
      rw [Nat.sub_mul]
      rw [Nat.mul_add,← Nat.mul_assoc, Nat.mul_comm (D*N) b] at h
      omega
    omega
  exact ⟨ha,hc,hh,j,G,hpow,hcop,hX,hW,by have := paid _ _ hm; omega,
    by have := paid _ _ he; omega⟩

end Collatz.Barrier.Strong.Factor
