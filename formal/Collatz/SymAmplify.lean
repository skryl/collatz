import Collatz.ZPadeWeight
import Collatz.SymPade
import Collatz.BarrierSlide

/-!
# Symmetric Padé certificates for charged sliding

Set both coefficient indices to A and the total degree to 2(A+B)
before scaling by the signed index. The reduced binomial quotient
gives a common factor in both coefficients. The same integer power
bounds and split obstruction apply as in the asymmetric slide.
-/

namespace Collatz.Barrier.Strong.Sym

open Pade

theorem amplify {P a c u v H : ℕ}
    (A B p T M E w J : ℕ)
    (hn : 0 < A ∧ 0 < B ∧ 0 < w)
    (hp : 2*(A+B)-A = p) (hs : (-1:ℤ)^A = -1)
    (ht : 3^(4*p) ≤ 2^T)
    (hM : 2^M * (13^(A+A) * 8^A * 110^(2*(A+B))) ≤
      9^p * (7^A*6^A * 104^(2*(A+B))))
    (hE : 2^E * (w+1+8)^(2*(A+B)) ≤ 8^p * ((w+1)^A*w^A))
    (hJ : 2^J * (A^A*B^B*2^(2*B))^8 ≤ ((A+B)^(A+B))^8)
    (hk : 0 < min (a/(3*p)) (c/(2*p))) (hH : H ≤ P+10)
    (hscale : ∀ l : ℕ, l ≤ min (a/(3*p)) (c/(2*p)) → min (a/(3*p)) (c/(2*p)) ≤ l+1 →
      3*(p*l) ≤ a ∧ 2*(p*l) ≤ c ∧ (a ≤ 3*(p*l)+T ∨ c ≤ 2*(p*l)+4*p) ∧
      8*(300000+(A+B)*l) ≤ 10000*J*l ∧
      8*(10000*(H+2)+300000+(A+B)*l) ≤ 10000*J*l+80000*(M*l) ∧
      8*(10000*(T+P+13)+300000+(A+B)*l) ≤ 10000*J*l+80000*(E*l))
    (hu : u ≤ 2^(P+10)) (hv : v ≤ 2^(P+10)) (hd : (2:ℕ)^a*u ≠ 3^c*v) :
    2^H < Nat.dist (2^a*u) (3^c*v) := by
  obtain ⟨hA,hB,hw⟩ := hn
  refine split_obstruction (2*(A+B)) A A p p T (4*p) M E H _ (by omega)
    hp hp hs (Nat.pow_le_pow_left (by decide) _) ht
    (main_all (A := 7) (B := 6) (by decide) (by decide) hM)
    (rem_all hw hE) hk hH ?_ hu hv hd
  intro l hle hge
  obtain ⟨ha,hc,hh,hj,hm,he⟩ := hscale l hle hge
  let j := (10000*J*l-8*(300000+(A+B)*l))/80000
  have hj' : 8*(10000*j + 300000 + (A+B)*l) ≤ 10000*J*l := by unfold j; omega
  obtain ⟨G,hpow,hcop,hX,hW⟩ := symmetric_divisor hA hB (by decide) hJ hj'
  exact ⟨ha,hc,hh,j,G,hpow,hcop,hX,hW,by unfold j; omega,by unfold j; omega⟩

end Collatz.Barrier.Strong.Sym
