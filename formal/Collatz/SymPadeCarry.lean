import Mathlib.Data.Nat.Choose.Factorization
import Collatz.SharpPade

/-!
# A binomial common factor for the symmetric Padé identity

For N = 2(A+B) and r = s = A, the reduced numerator of
choose(A+B,A) / choose(2B,B) divides every summand of both coefficients.
A prime power contributing to this quotient creates a carry in at least
one of the two binomials of each nonzero summand.
-/

namespace Collatz.Barrier.Strong.Pade

open Nat Finset

private theorem carry_top {d n k : ℕ} (h : k ≤ n)
    (hc : k % d + (n-k) % d < d) : k % d ≤ n % d := by
  have he : n % d = k % d + (n-k) % d := by
    rw [← Nat.mod_eq_of_lt hc, ← Nat.add_mod, Nat.add_sub_of_le h]
  omega

private theorem carry_low {a b i d : ℕ} (hd : 0 < d) (hi : i ≤ 2*(a+b))
    (hc : d ≤ a % d + b % d) (hb : b % d + b % d < d)
    (hn : i % d + (2*(a+b)-i) % d < d) : i % d + d < 2*(a % d) := by
  have h := carry_top hi hn
  have ha := Nat.mod_lt a hd
  have h₁ : (a+b) % d = a % d + b % d - d := by
    rw [Nat.add_mod, Nat.mod_eq_sub_mod hc, Nat.mod_eq_of_lt (by omega)]
  have h₂ : (a+b) % d + (a+b) % d < d := by omega
  rw [two_mul, Nat.add_mod, Nat.mod_eq_of_lt h₂] at h
  omega

private theorem carry {a b i j d : ℕ} (hd : 0 < d) (hi : i ≤ 2*(a+b))
    (hj : a ≤ j) (hij : (i ≤ a ∧ j = a+a-i) ∨ i = a+j+1)
    (hc : d ≤ a % d + b % d) :
    d ≤ b % d + b % d ∨ d ≤ i % d + (2*(a+b)-i) % d ∨
      d ≤ a % d + (j-a) % d := by
  by_contra! h
  have h₁ := carry_low hd hi hc h.1 h.2.1
  rcases hij with ⟨hi',rfl⟩ | h'
  · have h₂ : a % d ≤ i % d + (a-i) % d := by
      calc
        _ = (i % d + (a-i) % d) % d := by
          rw [← Nat.add_mod, Nat.add_sub_of_le hi']
        _ ≤ _ := Nat.mod_le _ _
    rw [show a+a-i-a = a-i by omega] at h
    omega
  · have h₂ := carry_top hj h.2.2
    have ha := Nat.mod_lt a hd
    have hj' := Nat.mod_lt j hd
    have h₃ : i % d = (a % d + j % d + 1) % d := by
      rw [h', ← Nat.mod_add_mod (a+j) d 1, Nat.add_mod a j d, Nat.mod_add_mod]
    have h₄ : d ≤ a % d + j % d + 1 := by omega
    have h₅ : a % d + j % d + 1 - d < d := by omega
    rw [Nat.mod_eq_sub_mod h₄, Nat.mod_eq_of_lt h₅] at h₃
    omega

private theorem carries_three {α : Type} (s : Finset α) (A B C D : α → Prop)
    [DecidablePred A] [DecidablePred B] [DecidablePred C] [DecidablePred D]
    (h : ∀ i, A i → B i ∨ C i ∨ D i) :
    #(s.filter A) ≤ #(s.filter B) + (#(s.filter C) + #(s.filter D)) := by
  classical
  apply le_trans _ ((card_union_le (s.filter B) (s.filter C ∪ s.filter D)).trans
    (Nat.add_le_add_left (card_union_le _ _) _))
  apply card_le_card
  intro i hi
  obtain ⟨hi,ha⟩ := mem_filter.mp hi
  simp only [mem_union, mem_filter, hi, true_and]
  exact h i ha

private theorem term_dvd {a b i j : ℕ} (hi : i ≤ 2*(a+b))
    (hij : (i ≤ a ∧ j = a+a-i) ∨ i = a+j+1) :
    (a+b).choose a ∣ (2*b).choose b * ((2*(a+b)).choose i * j.choose a) := by
  by_cases hj : a ≤ j
  · rw [← factorization_prime_le_iff_dvd (Nat.choose_pos (by omega)).ne'
        (Nat.mul_ne_zero (Nat.choose_pos (by omega)).ne'
          (Nat.mul_ne_zero (Nat.choose_pos hi).ne' (Nat.choose_pos hj).ne'))]
    intro p hp
    let n := log p (2*(a+b)) + 1
    have h : ∀ u ≤ 2*(a+b), log p u < n := fun _ hu =>
      (log_mono_right hu).trans_lt (Nat.lt_succ_self _)
    rw [factorization_mul (Nat.choose_pos (by omega)).ne'
          (Nat.mul_ne_zero (Nat.choose_pos hi).ne' (Nat.choose_pos hj).ne'),
        factorization_mul (Nat.choose_pos hi).ne' (Nat.choose_pos hj).ne',
        Finsupp.add_apply, Finsupp.add_apply,
        factorization_choose hp (by omega) (h (a+b) (by omega)),
        factorization_choose hp (by omega) (h (2*b) (by omega)),
        factorization_choose hp hi (h _ le_rfl),
        factorization_choose hp hj (h j (by omega)),
        Nat.add_sub_cancel_left, show 2*b-b = b by omega]
    exact carries_three _ _ _ _ _ (fun _ => carry (Nat.pow_pos hp.pos) hi hj hij)
  · rw [choose_eq_zero_of_lt (by omega : j < a), mul_zero, mul_zero]
    exact dvd_zero _

theorem symmetric_main (a b : ℕ) :
    (a+b).choose a ∣ (2*b).choose b * mainPart (2*(a+b)) a a := by
  unfold mainPart
  rw [Finset.mul_sum]
  apply Finset.dvd_sum
  intro i _
  split
  · next hi =>
    rw [← Nat.mul_assoc]
    exact dvd_mul_of_dvd_left (term_dvd (by omega) (.inl ⟨hi,rfl⟩)) _
  · rw [Nat.mul_zero]; exact dvd_zero _

theorem symmetric_remainder (a b : ℕ) :
    (a+b).choose a ∣ (2*b).choose b * remainder (2*(a+b)) a a := by
  unfold remainder
  rw [Finset.mul_sum]
  apply Finset.dvd_sum
  intro i hi
  have := mem_range.mp hi
  split
  · rw [Nat.mul_zero]; exact dvd_zero _
  · next h =>
    rw [← Nat.mul_assoc]
    exact dvd_mul_of_dvd_left (term_dvd (by omega) (.inr (by omega))) _

private theorem strip_denominator {u v t : ℕ} (hu : 0 < u) (h : u ∣ v*t) :
    u / u.gcd v ∣ t := by
  have hg := Nat.gcd_pos_of_pos_left v hu
  apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left
  apply Nat.dvd_of_mul_dvd_mul_left hg
  rw [← Nat.mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
    Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
  exact h

/-- Removing the three-part of the reduced numerator costs at most
one factor of the top index of the numerator binomial. -/
theorem symmetric_factor (a b : ℕ) :
    ∃ G : ℕ, (a+b).choose a ≤ G * (2*b).choose b * (a+b+1) ∧ G.Coprime 3 ∧
      G ∣ mainPart (2*(a+b)) a a ∧ G ∣ remainder (2*(a+b)) a a := by
  let u := (a+b).choose a
  let v := (2*b).choose b
  let w := u / u.gcd v
  have hu : 0 < u := choose_pos (by omega)
  have hv : 0 < v := choose_pos (by omega)
  have hg := Nat.gcd_pos_of_pos_left v hu
  have hw : 0 < w := Nat.div_pos (Nat.le_of_dvd hu (Nat.gcd_dvd_left _ _)) hg
  refine ⟨ordCompl[3] w, ?_, (coprime_ordCompl Nat.prime_three hw.ne').symm,
    (ordCompl_dvd w 3).trans (strip_denominator hu (symmetric_main a b)),
    (ordCompl_dvd w 3).trans (strip_denominator hu (symmetric_remainder a b))⟩
  have hwu : w ∣ u := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  have he : w.factorization 3 ≤ log 3 (a+b+1) :=
    (factorization_le_factorization_of_dvd_right hwu hw.ne' hu.ne').trans
      (factorization_choose_le_log.trans (Nat.log_mono_right (Nat.le_succ _)))
  have hp : ordProj[3] w ≤ a+b+1 :=
    (Nat.pow_le_pow_right (by decide : 0 < 3) he).trans (Nat.pow_log_le_self _ (by omega))
  calc
    u = ordCompl[3] w * u.gcd v * ordProj[3] w := by
      rw [Nat.mul_comm _ (ordProj[3] w), ← Nat.mul_assoc, ordProj_mul_ordCompl_eq_self,
        Nat.mul_comm]
      exact (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_of_dvd hv
        (Nat.gcd_dvd_right _ _))) hp

end Collatz.Barrier.Strong.Pade
