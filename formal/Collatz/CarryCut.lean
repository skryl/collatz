import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rational cut for the minimum inverse cost

Only integer arithmetic is needed. The inequality comparing exponential
rates at a/b determines which of two opposite finite tests holds. The
positive test produces a pair of block parameters, the negative test
excludes full ternary coverage by short words at every length.
-/

namespace Collatz.Carry

open Finset

/-- A regular word has final label one, so the binomial counts possible
interior positions. The last comparison pays for public reserve data. -/
def Admissible (L A : ℕ) : Prop :=
  2 ≤ L ∧ L ≤ A ∧ 3^L < (A-2).choose (L-2) ∧ 2 * (6*L+2) < 2^(L-1)

def threshold (a b : ℕ) := 3^b * b^b * (a-b)^(a-b)

private theorem repeat_choose (s n b : ℕ) : s.choose n ^ b ≤ (s*b).choose (n*b) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ, Nat.mul_succ, Nat.mul_succ n, Nat.add_choose_eq]
    refine (Nat.mul_le_mul_right _ ih).trans ?_
    exact single_le_sum (s := antidiagonal (n*b+n)) (a := (n*b,n))
      (f := fun x => (s*b).choose x.1 * s.choose x.2)
      (fun _ _ => Nat.zero_le _) (mem_antidiagonal.mpr rfl)

private def term (n b d i : ℕ) := b^i * d^(n-i) * n.choose i

private theorem sum_term (n b d : ℕ) :
    (∑ i ∈ range (n+1), term n b d i) = (b+d)^n := by
  simp only [term, add_pow b d, Nat.cast_id]

private theorem term_lt {n i b d : ℕ} (hi : 0 < i) (hin : i ≤ n) (hd : 0 < d) :
    term n b d i < (b+d)^n := by
  rw [← sum_term]
  apply single_lt_sum (j := 0) hi.ne (mem_range_succ_iff.mpr hin)
    (mem_range_succ_iff.mpr (Nat.zero_le n))
  · simp [term, Nat.pow_pos hd]
  · exact fun _ _ _ => Nat.zero_le _

private theorem core {m a b : ℕ} :
    term (a*m) b (a-b) (b*m) = (b^b * (a-b)^(a-b))^m * (a*m).choose (b*m) := by
  rw [term, ← Nat.sub_mul, mul_pow, ← pow_mul, ← pow_mul]

/-- Below the entropy threshold, even the unpruned count of possible
positive words of length n and total at most floor(a*n/b) is too small. -/
theorem short_count {a b n : ℕ} (hb : 0 < b) (hba : b < a) (hn : 0 < n)
    (h : a^a ≤ threshold a b) :
    (a*n/b).choose n < 3^n := by
  have hd := Nat.sub_pos_of_lt hba
  have ht := term_lt (b := b) (Nat.mul_pos hb hn)
    (Nat.mul_le_mul_right n hba.le) hd
  rw [core, Nat.add_sub_of_le hba.le, pow_mul] at ht
  have hu := ht.trans_le (Nat.pow_le_pow_left h n)
  unfold threshold at hu
  rw [mul_assoc (3^b), mul_pow (3^b), ← pow_mul 3, Nat.mul_comm b n, pow_mul 3,
    mul_comm ((3^n)^b), Nat.mul_comm n b] at hu
  have hz : (a*n).choose (b*n) < (3^n)^b := by
    exact (mul_lt_mul_iff_right₀ (by positivity : 0 < (b^b*(a-b)^(a-b))^n)).mp hu
  apply (Nat.pow_lt_pow_iff_left hb.ne').mp
  refine (repeat_choose (a*n/b) n b).trans_lt ?_
  rw [Nat.mul_comm n b]
  exact (Nat.choose_le_choose _ (Nat.div_mul_le_self _ _)).trans_lt hz

private theorem term_step {n i b d : ℕ} (hi : i < n) :
    term n b d (i+1) * ((i+1)*d) = term n b d i * ((n-i)*b) := by
  have he : d^(n-i) = d^(n-(i+1))*d := by
    rw [← pow_succ, show n - (i+1) + 1 = n-i by omega]
  unfold term
  rw [pow_succ, he]
  calc
    _ = b^i * d^(n-(i+1))*d*b * (n.choose (i+1) * (i+1)) := by ring
    _ = _ := by rw [Nat.choose_succ_right_eq]; ring

private theorem term_max {a b : ℕ} (hba : b < a) (m i : ℕ) (hi : i ≤ a*m) :
    term (a*m) b (a-b) i ≤ term (a*m) b (a-b) (b*m) := by
  have hcent : (b*m)*(a-b) = (a*m-b*m)*b := by rw [← Nat.sub_mul]; ring
  have hd := Nat.sub_pos_of_lt hba
  rcases le_total i (b*m) with h | h
  · clear hi
    induction h using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ i hi ih =>
      refine le_trans ?_ ih
      have hlo : (i+1)*(a-b) ≤ (a*m-i)*b := by
        refine (Nat.mul_le_mul_right _ hi).trans ?_
        rw [hcent]
        exact Nat.mul_le_mul_right _ (Nat.sub_le_sub_left (by omega) _)
      have hit : i < a*m := hi.trans_le (Nat.mul_le_mul_right m hba.le)
      apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.succ_pos i) hd)
      rw [term_step hit]
      exact Nat.mul_le_mul_left _ hlo
  · induction i, h using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi' ih =>
      refine le_trans ?_ (ih (by omega))
      have hup : (a*m-i)*b ≤ (i+1)*(a-b) := by
        have hz := Nat.mul_le_mul_right b (Nat.sub_le_sub_left hi' (a*m))
        rw [← hcent] at hz
        exact hz.trans (Nat.mul_le_mul_right _ (by omega))
      apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.succ_pos i) hd)
      rw [term_step hi]
      exact Nat.mul_le_mul_left _ hup

private theorem bound_center {a b : ℕ} (hba : b < a) (m : ℕ) :
    (a^a)^m ≤ (a*m+1) * ((b^b*(a-b)^(a-b))^m * (a*m).choose (b*m)) := by
  have h := sum_le_sum (s := range (a*m+1)) (f := term (a*m) b (a-b))
    (g := fun _ => term (a*m) b (a-b) (b*m))
    (fun i hi => term_max hba m i (mem_range_succ_iff.mp hi))
  rw [sum_term, Nat.add_sub_of_le hba.le, sum_const, card_range, smul_eq_mul,
    core, pow_mul] at h
  exact h

private theorem growth {m x c : ℕ} (hx : 0 < x) (hm : 2*c*x^2+3 ≤ m) :
    m*c*x^m < (x+1)^m := by
  have hm' : 2 ≤ m := by omega
  have hq : m*c*x^2 < m.choose 2 := by
    have hsub : 2*c*x^2 < m-1 := by omega
    have hz := Nat.mul_lt_mul_of_pos_left hsub (show 0 < m by omega)
    have hmul := Nat.choose_succ_right_eq m 1
    rw [Nat.choose_one_right] at hmul
    change m.choose 2 * 2 = m * (m-1) at hmul
    nlinarith only [hz,hmul]
  rw [add_comm, add_pow]
  have hw : x^m = x^2*x^(m-2) := by rw [← pow_add, Nat.add_sub_of_le hm']
  refine lt_of_lt_of_le ?_ (single_le_sum (a := 2) (s := range (m+1))
    (f := fun i => (1:ℕ)^i * x^(m-i) * ↑(m.choose i))
    (fun _ _ => Nat.zero_le _) (mem_range_succ_iff.mpr hm'))
  rw [hw, one_pow, one_mul, ← mul_assoc, mul_comm _ (m.choose _)]
  exact Nat.mul_lt_mul_of_pos_right hq (Nat.pow_pos hx)

private theorem enough_regular {a b m : ℕ} (hb : 0 < b) (hba : b < a)
    (h : threshold a b < a^a)
    (hm : 2 * (9*(a+1)) * (threshold a b)^2 + 3 ≤ m) :
    3^(b*m+2) < (a*m).choose (b*m) := by
  have hd := Nat.sub_pos_of_lt hba
  have ht : 0 < threshold a b := by unfold threshold; positivity
  have hbound := growth ht hm
  have hpow := (hbound.trans_le (Nat.pow_le_pow_left h m)).trans_le (bound_center hba m)
  have hm' : 1 ≤ m := by omega
  have hmul : (a*m+1)*9 ≤ m*(9*(a+1)) := by nlinarith
  have hx := (Nat.mul_le_mul_right _ hmul).trans_lt hpow
  have heq : (a*m+1)*9*(threshold a b)^m =
      ((a*m+1) * (b^b*(a-b)^(a-b))^m) * 3^(b*m+2) := by
    unfold threshold
    rw [mul_assoc (3^b), mul_pow (3^b), pow_add, pow_mul]
    ring
  rw [heq, ← mul_assoc] at hx
  exact Nat.lt_of_mul_lt_mul_left hx

/-- Every rational point strictly above the cut admits a finite block
certificate of strictly smaller mean. -/
theorem admissible_of_gt {a b : ℕ} (hb : 0 < b) (hba : b < a)
    (h : threshold a b < a^a) :
    ∃ L A, Admissible L A ∧ A*b < a*L := by
  let m := 2 * (9*(a+1)) * (threshold a b)^2 + 40
  have hm : 40 ≤ m := by dsimp [m]; omega
  have hmb := hm.trans (Nat.le_mul_of_pos_left m hb)
  refine ⟨b*m+2, a*m+2, ⟨by omega, ?_, ?_, ?_⟩, ?_⟩
  · exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hba.le) _
  · rw [Nat.add_sub_cancel, Nat.add_sub_cancel]
    apply enough_regular hb hba h
    dsimp [m]
    omega
  · have hg := growth (m := b*m+1) (x := 1) (c := 16) (by decide) (by omega)
    rw [one_pow, mul_one, show 1+1 = (2:ℕ) by rfl] at hg
    rw [show b*m+2-1 = b*m+1 by omega]
    exact lt_of_le_of_lt (by omega) hg
  · nlinarith

end Collatz.Carry
