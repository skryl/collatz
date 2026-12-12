import Collatz.ZPadeWeight
import Collatz.BarrierSlide

/-!
# Charged sliding with an amplified Padé certificate

The discrepancy is measured at the two ends before choosing the Padé
degrees. The larger discrepancies have larger available exponents.
-/

namespace Collatz.Barrier.Strong.Z

open Pade

/-- A simultaneous divisor bound for the main term and remainder. -/
def Amplification : Prop :=
  ∀ {N r s B j : ℕ}, 10000 ≤ B → 2*B ≤ N → r ≤ B → s ≤ B → N ≤ r+s+B →
    1200*j + 240000 + 1924*B ≤ 795*N →
    ∃ G : ℕ, 2^j ≤ G ∧ Nat.Coprime G 3 ∧ G ∣ mainPart N r s ∧ G ∣ remainder N r s

/-- It suffices to check three exponent comparisons on either of two scales.
The threshold `j` for the common factor can then be chosen by division. -/
theorem amplify {P a c u v H : ℕ} (hG : Amplification)
    (N r s p q T M E B A C w : ℕ)
    (hn : 2*B ≤ N ∧ r ≤ B ∧ s ≤ B ∧ N ≤ r+s+B)
    (hp : N-s = p) (hq : N-r = q)
    (hs : (-1:ℤ)^r = -1) (hxy : 8^p ≤ 9^q) (ht : 3^(4*q) ≤ 2^T)
    (hw : 0 < A ∧ 0 < C ∧ 0 < w)
    (hM : 2^M * ((A+C)^(r+s) * 8^s * (C+8*(A+C))^N) ≤
      9^q * (A^r*C^s * (8*(A+C))^N))
    (hE : 2^E * (w+1+8)^N ≤ 8^p * ((w+1)^s*w^r))
    (hk : 0 < min (a/(3*p)) (c/(2*q))) (hH : H ≤ P+10)
    (hscale : ∀ l : ℕ, l ≤ min (a/(3*p)) (c/(2*q)) → min (a/(3*p)) (c/(2*q)) ≤ l+1 →
      3*(p*l) ≤ a ∧ 2*(q*l) ≤ c ∧ (a ≤ 3*(p*l)+T ∨ c ≤ 2*(q*l)+4*q) ∧
      10000 ≤ B*l ∧ 240000+1924*(B*l) ≤ 795*(N*l) ∧
      1200*(H+2)+240000+1924*(B*l) ≤ 795*(N*l)+1200*(M*l) ∧
      1200*(T+P+13)+240000+1924*(B*l) ≤ 795*(N*l)+1200*(E*l))
    (hu : u ≤ 2^(P+10)) (hv : v ≤ 2^(P+10)) (hd : (2:ℕ)^a*u ≠ 3^c*v) :
    2^H < Nat.dist (2^a*u) (3^c*v) := by
  obtain ⟨h₂, hr, hs', hn'⟩ := hn
  refine split_obstruction N r s p q T (4*q) M E H _ (by omega) hp hq hs hxy ht
    (main_all hw.1 hw.2.1 hM) (rem_all hw.2.2 hE) hk hH ?_ hu hv hd
  intro l hle hge
  obtain ⟨ha,hc,hh,hb,hj,hm,he⟩ := hscale l hle hge
  let j := (795*(N*l) - (240000+1924*(B*l)))/1200
  have hj' : 1200*j + 240000 + 1924*(B*l) ≤ 795*(N*l) := by unfold j; omega
  obtain ⟨G,hpow,hcop,hA,hW⟩ := hG hb (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ h₂)
    (Nat.mul_le_mul_right _ hr) (Nat.mul_le_mul_right _ hs')
    (by rw [← Nat.add_mul, ← Nat.add_mul]; exact Nat.mul_le_mul_right _ hn') hj'
  exact ⟨ha,hc,hh,j,G,hpow,hcop,hA,hW,by unfold j; omega,by unfold j; omega⟩

end Collatz.Barrier.Strong.Z
