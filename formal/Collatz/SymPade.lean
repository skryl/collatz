import Mathlib.Data.Nat.Choose.Bounds
import Collatz.SymPadeCarry

/-!
# Exponential size of a symmetric Padé factor

The binomial mass with success probability a/(a+b) has its maximum
at a*l successes among (a+b)*l trials. This costs only (a+b)*l+1
relative to the sum of all masses. We retain the same polynomial
factor once more for the discarded three-part.
-/

namespace Collatz.Barrier.Strong.Pade

open Nat Finset

private def atom (a b n i : ℕ) : ℕ := a^i * b^(n-i) * n.choose i

private theorem atom_step {a b n i : ℕ} (hi : i < n) :
    atom a b n (i+1) * ((i+1)*b) = atom a b n i * ((n-i)*a) := by
  unfold atom
  rw [pow_succ]
  calc
    _ = a^i * (b^(n-(i+1))*b) * (n.choose (i+1)*(i+1)) * a := by ring
    _ = _ := by
      rw [← pow_succ, show n-(i+1)+1=n-i by omega, Nat.choose_succ_right_eq]
      ring

private theorem atom_up {a b l i : ℕ} (hb : 0 < b) (hi : i < a*l) :
    atom a b ((a+b)*l) i ≤ atom a b ((a+b)*l) (i+1) := by
  have he := Nat.add_mul a b l
  have hw : (i+1)*b ≤ ((a+b)*l-i)*a := by
    calc
      _ ≤ a*l*b := Nat.mul_le_mul_right _ hi
      _ = b*l*a := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.succ_pos i) hb)
  rw [atom_step (by omega)]
  exact Nat.mul_le_mul_left _ hw

private theorem atom_down {a b l i : ℕ} (hb : 0 < b) (hi : a*l ≤ i) (hi' : i < (a+b)*l) :
    atom a b ((a+b)*l) (i+1) ≤ atom a b ((a+b)*l) i := by
  have he := Nat.add_mul a b l
  have hw : ((a+b)*l-i)*a ≤ (i+1)*b := by
    calc
      _ ≤ b*l*a := Nat.mul_le_mul_right _ (by omega)
      _ = a*l*b := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.succ_pos i) hb)
  rw [atom_step hi']
  exact Nat.mul_le_mul_left _ hw

private theorem atom_peak {a b l i : ℕ} (hb : 0 < b) (hi : i ≤ (a+b)*l) :
    atom a b ((a+b)*l) i ≤ atom a b ((a+b)*l) (a*l) := by
  rcases Nat.le_total i (a*l) with h | h
  · suffices ∀ j, i ≤ j → j ≤ a*l →
        atom a b ((a+b)*l) i ≤ atom a b ((a+b)*l) j from this _ h le_rfl
    intro j hij
    induction j, hij using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j hij ih =>
      intro h'
      exact (ih (by omega)).trans (atom_up hb h')
  · induction i, h using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi' ih =>
      exact (atom_down hb hi' hi).trans (ih (by omega))

theorem binomial_peak_bound {a b : ℕ} (hb : 0 < b) (l : ℕ) :
    ((a+b)^(a+b))^l ≤ ((a+b)*l).choose (a*l) * ((a+b)*l+1) * (a^a*b^b)^l := by
  have h := sum_le_card_nsmul (range ((a+b)*l+1)) (atom a b ((a+b)*l))
    (atom a b ((a+b)*l) (a*l)) (fun _ hi => atom_peak hb (Nat.le_of_lt_succ (mem_range.mp hi)))
  rw [card_range, smul_eq_mul] at h
  rw [← pow_mul, add_pow]
  apply h.trans
  unfold atom
  rw [show (a+b)*l-a*l=b*l by rw [Nat.add_mul]; omega, pow_mul a, pow_mul b, mul_pow]
  exact le_of_eq (by ring)

/-- Size comparison using only integer powers. -/
theorem symmetric_scale {a b : ℕ} (hb : 0 < b) (l : ℕ) :
    ∃ G : ℕ, ((a+b)^(a+b))^l ≤ (G * ((a+b)*l+1)^2) * (a^a*b^b*2^(2*b))^l ∧
      G.Coprime 3 ∧ G ∣ mainPart (2*(a+b)*l) (a*l) (a*l) ∧
      G ∣ remainder (2*(a+b)*l) (a*l) (a*l) := by
  obtain ⟨G,hg,hg',hm,hr⟩ := symmetric_factor (a*l) (b*l)
  refine ⟨G,?_,hg',?_,?_⟩
  · rw [← Nat.add_mul] at hg
    have hc := hg.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left G
      (Nat.choose_le_two_pow _ _)))
    apply (binomial_peak_bound hb l).trans
    apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)).trans
    rw [mul_pow (a^a*b^b), ← pow_mul, Nat.mul_assoc 2 b l]
    exact le_of_eq (by ring)
  · rwa [Nat.mul_assoc 2 (a+b) l, Nat.add_mul]
  · rwa [Nat.mul_assoc 2 (a+b) l, Nat.add_mul]

set_option exponentiation.threshold 20000 in
private theorem overhead (n : ℕ) : ((n+1)^2)^10000 ≤ 2^(300000+n) := by
  have ht (t : ℕ) : 20000*(t+1) ≤ 2^(t+15) := by
    induction t with
    | zero => decide
    | succ t ih =>
      rw [Nat.succ_add, pow_succ]
      omega
  have h : n+1 ≤ 2^(n/20000+15) := by
    apply le_trans _ (ht _)
    omega
  rw [← pow_mul]
  apply le_trans (Nat.pow_le_pow_left h _)
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

set_option exponentiation.threshold 20000 in
/-- A fixed rational comparison of binomial weights yields a uniform
common divisor at every scale satisfying the indicated precision budget. -/
theorem symmetric_divisor {a b l D J j : ℕ} (ha : 0 < a) (hb : 0 < b) (hD : 0 < D)
    (hr : 2^J * (a^a*b^b*2^(2*b))^D ≤ ((a+b)^(a+b))^D)
    (hj : D * (10000*j + 300000 + (a+b)*l) ≤ 10000*J*l) :
    ∃ G : ℕ, 2^j ≤ G ∧ G.Coprime 3 ∧ G ∣ mainPart ((2*(a+b))*l) (a*l) (a*l) ∧
      G ∣ remainder ((2*(a+b))*l) (a*l) (a*l) := by
  obtain ⟨G,hg,hg',hm,he⟩ := symmetric_scale (a := a) hb l
  refine ⟨G,?_,hg',hm,he⟩
  have h₁ := Nat.pow_le_pow_left hr l
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm D l, pow_mul _ l D,
    pow_mul _ l D] at h₁
  have h₂ := h₁.trans (Nat.pow_le_pow_left hg D)
  rw [mul_pow (G * _)] at h₂
  have h₃ := Nat.le_of_mul_le_mul_right h₂ (by positivity)
  have h₄ := Nat.pow_le_pow_left h₃ 10000
  rw [← pow_mul, ← pow_mul, Nat.mul_comm D, pow_mul _ 10000 D, mul_pow] at h₄
  have h₅ := h₄.trans (Nat.pow_le_pow_left
    (Nat.mul_le_mul_left _ (overhead ((a+b)*l))) _)
  have h₆ : ((2^j)^10000*2^(300000+(a+b)*l))^D ≤
      (G^10000 * 2^(300000+(a+b)*l))^D := by
    apply le_trans _ h₅
    rw [← pow_mul, ← pow_add, ← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    convert hj using 1 <;> ring
  have h₇ := (Nat.pow_le_pow_iff_left hD.ne').mp h₆
  exact (Nat.pow_le_pow_iff_left (by decide : 10000 ≠ 0)).mp
    (Nat.le_of_mul_le_mul_right h₇ (by positivity))

end Collatz.Barrier.Strong.Pade
