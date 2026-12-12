import Collatz.FactorQuotient
import Collatz.SymPade

/-!
# Factorial products via multinomial weights

Expand a multinomial one binomial at a time. At the proportional
multiplicities its term lies between the sum and the sum divided by
one linear factor for each list entry.
-/

namespace Collatz.Barrier.Strong.Factor

open Nat Finset Pade

private theorem scale_choose (a b l : ℕ) :
    ((a+b)*l).choose (a*l) * (a*l)! * (b*l)! = ((a+b)*l)! := by
  rw [Nat.add_mul]
  simpa using Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (a*l) (b*l))

private theorem scale_lower (a b l : ℕ) :
    ((a+b)^(a+b))^l ≤ ((a+b)*l).choose (a*l) * ((a+b)*l+1) * (a^a*b^b)^l := by
  by_cases h : b = 0
  · subst b
    simp
    exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  exact binomial_peak_bound (Nat.pos_of_ne_zero h) l

private theorem scale_upper (a b l : ℕ) :
    ((a+b)*l).choose (a*l) * (a^a*b^b)^l ≤ ((a+b)^(a+b))^l := by
  have h : a*l ≤ (a+b)*l := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  rw [← pow_mul, add_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm]
  have he := Finset.single_le_sum
    (f := fun i => a^i * b^((a+b)*l-i) * ((a+b)*l).choose i)
    (s := range ((a+b)*l+1)) (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le h))
  rwa [show (a+b)*l-a*l=b*l by rw [Nat.add_mul]; omega] at he

theorem rate_pos (P : List ℕ) : 0 < rate P := by
  induction P with
  | nil => exact Nat.one_pos
  | cons t ts ih =>
    apply Nat.mul_pos _ ih
    by_cases ht : t = 0
    · subst t; exact Nat.one_pos
    exact Nat.pow_pos (Nat.pos_of_ne_zero ht)

private theorem multi_upper (P : List ℕ) (l : ℕ) :
    (P.sum*l)! * (rate P)^l ≤ (P.sum^P.sum)^l * factorials P l := by
  induction P with
  | nil => simp [factorials, rate]
  | cons a ts ih =>
    let b := ts.sum
    let z := ((a+b)*l).choose (a*l)
    rw [List.sum_cons, rate, factorials]
    calc
      _ = z * (a*l)! * (a^a)^l * ((b*l)! * (rate ts)^l) := by
        rw [← scale_choose, mul_pow]
        unfold z b
        ring
      _ ≤ z * (a*l)! * (a^a)^l * ((b^b)^l * factorials ts l) := Nat.mul_le_mul_left _ ih
      _ = (z * (a^a*b^b)^l) * ((a*l)! * factorials ts l) := by rw [mul_pow]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (scale_upper _ _ _)

private theorem multi_lower (P : List ℕ) (l : ℕ) :
    (P.sum^P.sum)^l * factorials P l ≤
      (P.sum*l)! * (rate P)^l * (P.sum*l+1)^P.length := by
  induction P with
  | nil => simp [factorials, rate]
  | cons a ts ih =>
    let b := ts.sum
    let z := ((a+b)*l).choose (a*l)
    let u := (a+b)*l+1
    have h : b*l+1 ≤ u :=
      Nat.add_le_add_right (Nat.mul_le_mul_right l (Nat.le_add_left _ _)) _
    have ih' : (b^b)^l * factorials ts l ≤
        (b*l)! * (rate ts)^l * u^ts.length :=
      ih.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _))
    rw [List.sum_cons, List.length_cons, rate, factorials]
    calc
      _ ≤ z*u*(a^a*b^b)^l * ((a*l)! * factorials ts l) :=
        Nat.mul_le_mul_right _ (scale_lower _ _ _)
      _ = z*u*(a^a)^l*(a*l)! * ((b^b)^l * factorials ts l) := by rw [mul_pow]; ring
      _ ≤ z*u*(a^a)^l*(a*l)! * ((b*l)! * (rate ts)^l * u^ts.length) :=
        Nat.mul_le_mul_left _ ih'
      _ = _ := by
        rw [← scale_choose, mul_pow, pow_succ]
        unfold z u b
        ring

variable {H A D J S L : ℕ} {P Q : List ℕ}

theorem Certificate.exponential (h : Certificate H A D J S L P Q) (l : ℕ) :
    ∃ G : ℕ, (rate P)^l ≤ G * (S*l+1)^L * (rate (A::Q))^l ∧ G.Coprime 3 ∧
      G ∣ mainPart (H*l) (A*l) (A*l) ∧ G ∣ remainder (H*l) (A*l) (A*l) := by
  obtain ⟨G,hg,hg',hm,hr⟩ := h.quotient l
  refine ⟨G,?_,hg',hm,hr⟩
  have hu := multi_upper P l
  have hl := multi_lower (A::Q) l
  rw [h.sumP] at hu
  rw [List.sum_cons, h.sumQ, List.length_cons] at hl
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos (S*l))
  calc
    _ ≤ (S^S)^l * (G * factorials (A::Q) l * (S*l+1)) :=
      hu.trans (Nat.mul_le_mul_left _ hg)
    _ = G * (S*l+1) * ((S^S)^l * factorials (A::Q) l) := by ring
    _ ≤ G * (S*l+1) * ((S*l)! * (rate (A::Q))^l * (S*l+1)^(Q.length+1)) :=
      Nat.mul_le_mul_left _ hl
    _ = _ := by rw [← h.count, pow_succ _ (Q.length+1)]; ring

end Collatz.Barrier.Strong.Factor
