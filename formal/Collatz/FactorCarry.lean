import Mathlib.Data.Nat.Choose.Factorization
import Collatz.FactorGrid

/-!
# Collecting the simultaneous carries in the Padé coefficients

At each prime power the excess of the numerator valuation is at most
one. If it is positive, every nonzero summand has a carry at this
prime power in at least one of the two binomials.
-/

namespace Collatz.Barrier.Strong.Factor

open Nat Finset Pade

def factorials : List ℕ → ℕ → ℕ
  | [], _ => 1
  | t :: ts, l => (t*l)! * factorials ts l

theorem factorials_pos (P : List ℕ) (l : ℕ) : 0 < factorials P l := by
  induction P with
  | nil => exact Nat.one_pos
  | cons k ks ih => exact Nat.mul_pos (Nat.factorial_pos _) ih

private theorem valuation {p j l : ℕ} {P : List ℕ} (hp : p.Prime)
    (hj : Nat.log p (P.sum*l) < j) :
    (factorials P l).factorization p = ∑ i ∈ Ico 1 j, floors P l (p^i) := by
  induction P with
  | nil => simp [factorials, floors]
  | cons k ks ih =>
    rw [List.sum_cons, Nat.add_mul] at hj
    rw [factorials, factorization_mul (Nat.factorial_ne_zero _) (factorials_pos _ _).ne',
      Finsupp.add_apply, factorization_factorial hp ((Nat.log_mono_right
        (Nat.le_add_right _ _)).trans_lt hj), ih ((Nat.log_mono_right
        (Nat.le_add_left _ _)).trans_lt hj), ← sum_add_distrib]
    rfl

private theorem no_carry {d n k : ℕ} (h : k ≤ n)
    (hc : k % d + (n-k) % d < d) : k % d ≤ n % d := by
  have he : n % d = k % d + (n-k) % d := by
    rw [← Nat.mod_eq_of_lt hc, ← Nat.add_mod, Nat.add_sub_of_le h]
  omega

private theorem carry {a N i j d : ℕ} (hd : 0 < d) (hi : i ≤ N)
    (hj : a ≤ j) (hij : (i ≤ a ∧ j = a+a-i) ∨ i = a+j+1)
    (hc : N % d + d < 2*(a % d)) :
    d ≤ i % d + (N-i) % d ∨ d ≤ a % d + (j-a) % d := by
  by_contra! h
  have h₁ := no_carry hi h.1
  rcases hij with ⟨hi',rfl⟩ | h'
  · have h₂ : a % d ≤ i % d + (a-i) % d := by
      calc
        _ = (i % d + (a-i) % d) % d := by
          rw [← Nat.add_mod, Nat.add_sub_of_le hi']
        _ ≤ _ := Nat.mod_le _ _
    rw [show a+a-i-a = a-i by omega] at h
    omega
  · have h₂ := no_carry hj h.2
    have ha := Nat.mod_lt a hd
    have hj' := Nat.mod_lt j hd
    have h₃ : i % d = (a % d + j % d + 1) % d := by
      rw [h', ← Nat.mod_add_mod (a+j) d 1, Nat.add_mod a j d, Nat.mod_add_mod]
    have h₄ : d ≤ a % d + j % d + 1 := by omega
    have h₅ : a % d + j % d + 1 - d < d := by omega
    rw [Nat.mod_eq_sub_mod h₄, Nat.mod_eq_of_lt h₅] at h₃
    omega

variable {H A D J S L : ℕ} {P Q : List ℕ}

private theorem bounds (h : Certificate H A D J S L P Q) {p : ℕ} (hp : p.Prime) (l : ℕ) :
    (factorials P l).factorization p ≤ (factorials (A::Q) l).factorization p +
      #{i ∈ Ico 1 (Nat.log p (S*l)+1) | (H*l) % (p^i) + p^i < 2*((A*l) % (p^i))} := by
  have hu : Nat.log p (P.sum*l) < Nat.log p (S*l)+1 := by rw [h.sumP]; omega
  have hv : Nat.log p ((A::Q).sum*l) < Nat.log p (S*l)+1 := by
    rw [List.sum_cons, h.sumQ]; omega
  rw [valuation hp hu, valuation hp hv]
  have hf := Finset.sum_le_sum (s := Ico 1 (Nat.log p (S*l)+1))
    (fun i _ => h.floor_bound l (Nat.pow_pos hp.pos (n := i)))
  rwa [Finset.sum_add_distrib, Finset.sum_boole] at hf

theorem Certificate.valuation_le (h : Certificate H A D J S L P Q)
    {p : ℕ} (hp : p.Prime) (l : ℕ) :
    (factorials P l).factorization p ≤
      (factorials (A::Q) l).factorization p + Nat.log p (S*l) := by
  apply (bounds h hp l).trans
  apply Nat.add_le_add_left
  apply (card_filter_le _ _).trans
  rw [Nat.card_Ico]
  omega

private theorem term_dvd (h : Certificate H A D J S L P Q)
    {i j l : ℕ} (hi : i ≤ H*l)
    (hij : (i ≤ A*l ∧ j = A*l+A*l-i) ∨ i = A*l+j+1) :
    factorials P l ∣ factorials (A::Q) l * ((H*l).choose i * j.choose (A*l)) := by
  by_cases hj : A*l ≤ j
  · rw [← factorization_prime_le_iff_dvd (factorials_pos _ _).ne'
        (Nat.mul_ne_zero (factorials_pos _ _).ne'
          (Nat.mul_ne_zero (Nat.choose_pos hi).ne' (Nat.choose_pos hj).ne'))]
    intro p hp
    have hv := Nat.mul_le_mul_right l h.size
    have ht := Nat.mul_le_mul_right l h.hH.le
    rw [Nat.mul_assoc] at ht
    have hn : ∀ u ≤ H*l, Nat.log p u < Nat.log p (S*l)+1 := fun _ hu =>
      Nat.lt_succ_of_le (Nat.log_mono_right (hu.trans hv))
    rw [factorization_mul (factorials_pos _ _).ne'
          (Nat.mul_ne_zero (Nat.choose_pos hi).ne' (Nat.choose_pos hj).ne'),
        factorization_mul (Nat.choose_pos hi).ne' (Nat.choose_pos hj).ne',
        Finsupp.add_apply, Finsupp.add_apply,
        factorization_choose hp hi (hn _ le_rfl),
        factorization_choose hp hj (hn j (by omega))]
    apply (bounds h hp l).trans
    apply Nat.add_le_add_left
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro t ht'
    obtain ⟨ht',hc⟩ := mem_filter.mp ht'
    simp only [mem_union, mem_filter, ht', true_and]
    exact carry (Nat.pow_pos hp.pos) hi hj hij hc
  · rw [choose_eq_zero_of_lt (by omega : j < A*l), mul_zero, mul_zero]
    exact dvd_zero _

theorem Certificate.main_dvd (h : Certificate H A D J S L P Q) (l : ℕ) :
    factorials P l ∣ factorials (A::Q) l * mainPart (H*l) (A*l) (A*l) := by
  unfold mainPart
  rw [Finset.mul_sum]
  apply Finset.dvd_sum
  intro i hi
  have := mem_range.mp hi
  split
  · next hi =>
    rw [← Nat.mul_assoc]
    exact dvd_mul_of_dvd_left (term_dvd h (by omega) (.inl ⟨hi,rfl⟩)) _
  · rw [Nat.mul_zero]; exact dvd_zero _

theorem Certificate.rem_dvd (h : Certificate H A D J S L P Q) (l : ℕ) :
    factorials P l ∣ factorials (A::Q) l * remainder (H*l) (A*l) (A*l) := by
  unfold remainder
  rw [Finset.mul_sum]
  apply Finset.dvd_sum
  intro i hi
  have := mem_range.mp hi
  split
  · rw [Nat.mul_zero]; exact dvd_zero _
  · next h' =>
    rw [← Nat.mul_assoc]
    exact dvd_mul_of_dvd_left (term_dvd h (by omega) (.inr (by omega))) _

end Collatz.Barrier.Strong.Factor
