import Collatz.FactorCarry

/-!
# Reduction of the factorial quotient

Clearing the denominator and removing factors of three gives a
divisor prime to three at the cost of one more linear factor.
-/

namespace Collatz.Barrier.Strong.Factor

open Nat Pade

private theorem cancel {u v t : ℕ} (hu : 0 < u) (h : u ∣ v*t) :
    u / u.gcd v ∣ t := by
  have hg := Nat.gcd_pos_of_pos_left v hu
  apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left
  apply Nat.dvd_of_mul_dvd_mul_left hg
  rw [← Nat.mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
    Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
  exact h

variable {H A D J S L : ℕ} {P Q : List ℕ}

theorem Certificate.quotient (h : Certificate H A D J S L P Q) (l : ℕ) :
    ∃ G : ℕ, factorials P l ≤ G * factorials (A::Q) l * (S*l+1) ∧ G.Coprime 3 ∧
      G ∣ mainPart (H*l) (A*l) (A*l) ∧ G ∣ remainder (H*l) (A*l) (A*l) := by
  let u := factorials P l
  let v := factorials (A::Q) l
  let w := u / u.gcd v
  have hu : 0 < u := factorials_pos _ _
  have hv : 0 < v := factorials_pos _ _
  have hg := Nat.gcd_pos_of_pos_left v hu
  have hw : 0 < w := Nat.div_pos (Nat.le_of_dvd hu (Nat.gcd_dvd_left _ _)) hg
  refine ⟨ordCompl[3] w, ?_, (coprime_ordCompl Nat.prime_three hw.ne').symm,
    (ordCompl_dvd w 3).trans (cancel hu (h.main_dvd l)),
    (ordCompl_dvd w 3).trans (cancel hu (h.rem_dvd l))⟩
  have he : w.factorization 3 ≤ Nat.log 3 (S*l+1) := by
    apply le_trans _ (Nat.log_mono_right (Nat.le_succ _))
    have ht : u.factorization 3 ≤ v.factorization 3 + Nat.log 3 (S*l) :=
      h.valuation_le Nat.prime_three l
    unfold w
    rw [Nat.factorization_div (Nat.gcd_dvd_left _ _), Finsupp.tsub_apply,
      Nat.factorization_gcd hu.ne' hv.ne', Finsupp.inf_apply]
    change u.factorization 3 - min (u.factorization 3) (v.factorization 3) ≤ _
    omega
  have hp : ordProj[3] w ≤ S*l+1 :=
    (Nat.pow_le_pow_right (by decide : 0 < 3) he).trans (Nat.pow_log_le_self _ (by omega))
  calc
    u = ordCompl[3] w * u.gcd v * ordProj[3] w := by
      rw [Nat.mul_comm _ (ordProj[3] w), ← Nat.mul_assoc, ordProj_mul_ordCompl_eq_self,
        Nat.mul_comm]
      exact (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_of_dvd hv
        (Nat.gcd_dvd_right _ _))) hp

end Collatz.Barrier.Strong.Factor
