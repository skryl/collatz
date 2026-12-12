import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Positivity

/-!
# A factorial quotient between two least common multiples

The Chebyshev weights at 1, 2, 3, 5 and 30 have a carry of zero or
one at every prime power. Each prime power above one sixth of the
top index, up to the top index, gives a carry.
-/

namespace Collatz.Barrier.Strong.Pade

open Finset Nat

def top (n : ℕ) := (30*n).factorial * n.factorial
def bot (n : ℕ) := (15*n).factorial * (10*n).factorial * (6*n).factorial
def weight (n : ℕ) := top n / bot n

theorem top_pos (n : ℕ) : 0 < top n :=
  Nat.mul_pos (factorial_pos _) (factorial_pos _)

theorem bot_pos (n : ℕ) : 0 < bot n :=
  Nat.mul_pos (Nat.mul_pos (factorial_pos _) (factorial_pos _)) (factorial_pos _)

private theorem carry (n d : ℕ) (hd : 0 < d) :
    let x := 30*n/d + n/d
    let y := 15*n/d + 10*n/d + 6*n/d
    (d ≤ 30*n → x ≤ y+1) ∧ (5*n < d → d ≤ 30*n → y+1 ≤ x) ∧ y ≤ x := by
  let z := 30*n/d
  have he (q i : ℕ) (h : 30 = q*i) : z/q = i*n/d := by
    unfold z
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm d, ← Nat.div_div_eq_div_mul,
      h, Nat.mul_assoc, Nat.mul_div_cancel_left]
    by_contra! hq
    simp [Nat.eq_zero_of_le_zero hq] at h
  have h₁ : d ≤ 30*n → 1 ≤ z := fun h => (Nat.le_div_iff_mul_le hd).mpr (by simpa)
  have h₂ : 5*n < d → z < 6 := fun h => (Nat.div_lt_iff_lt_mul hd).mpr (by omega)
  have hh : z/30 = n/d := by simpa using he 30 1 (by decide)
  dsimp only
  rw [← hh, ← he 2 15 (by decide), ← he 3 10 (by decide), ← he 5 6 (by decide)]
  change (d ≤ 30*n → z+z/30 ≤ _) ∧ (_ → _ → _ ≤ z+z/30) ∧ _ ≤ z+z/30
  omega

private theorem facs {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (bot n).factorization p + log p (30*n) ≤
      (top n).factorization p + log p (5*n) ∧
    (top n).factorization p ≤ (bot n).factorization p + log p (30*n) := by
  let b := log p (30*n)
  let I := Ico 1 (b+1)
  let x (i : ℕ) := 30*n/p^i + n/p^i
  let y (i : ℕ) := 15*n/p^i + 10*n/p^i + 6*n/p^i
  have hle (k : ℕ) (hk : k ≤ 30*n) : log p k < b+1 :=
    Nat.lt_succ_of_le (Nat.log_mono_right hk)
  have hx : (top n).factorization p = ∑ i ∈ I, x i := by
    rw [top, Nat.factorization_mul (factorial_ne_zero _) (factorial_ne_zero _),
      Finsupp.add_apply, factorization_factorial hp (hle _ le_rfl),
      factorization_factorial hp (hle n (by omega)), ← sum_add_distrib]
  have hy : (bot n).factorization p = ∑ i ∈ I, y i := by
    rw [bot, Nat.factorization_mul
      (mul_ne_zero (factorial_ne_zero _) (factorial_ne_zero _)) (factorial_ne_zero _),
      Nat.factorization_mul (factorial_ne_zero _) (factorial_ne_zero _),
      Finsupp.add_apply, Finsupp.add_apply, factorization_factorial hp (hle _ (by omega)),
      factorization_factorial hp (hle _ (by omega)), factorization_factorial hp (hle _ (by omega)),
      ← sum_add_distrib, ← sum_add_distrib]
  have hq (i : ℕ) (hi : i ∈ I) : p^i ≤ 30*n := by
    have h : i ≤ log p (30*n) := Nat.le_of_lt_succ (mem_Ico.mp hi).2
    have hz : 30*n ≠ 0 := by
      intro he
      rw [he,Nat.log_zero_right] at h
      exact (mem_Ico.mp hi).1.not_gt (by omega)
    exact (Nat.pow_le_pow_right hp.pos h).trans (pow_log_le_self _ hz)
  have hi : log p (30*n) = ∑ _i ∈ I, 1 := by simp [I,b]
  have hj : (∑ i ∈ I, if i ≤ log p (5*n) then 1 else 0) ≤ log p (5*n) := by
    rw [← sum_filter]
    calc
      _ ≤ ∑ _i ∈ Ico 1 (log p (5*n)+1), 1 := by
        apply sum_le_sum_of_subset
        intro i h
        exact mem_Ico.mpr ⟨(mem_Ico.mp (mem_filter.mp h).1).1,
          Nat.lt_succ_of_le (mem_filter.mp h).2⟩
      _ = _ := by simp
  rw [hx,hy,hi]
  constructor
  · refine le_trans ?_ (Nat.add_le_add_left hj _)
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun i h => ?_
    have hc := carry n (p^i) (pow_pos hp.pos i)
    unfold x y
    split
    · exact Nat.add_le_add_right hc.2.2 1
    · next h' =>
      rw [Nat.add_zero]
      exact hc.2.1 (lt_of_not_ge fun h₅ => h' (Nat.le_log_of_pow_le hp.one_lt h₅)) (hq i h)
  · rw [← sum_add_distrib]
    exact sum_le_sum fun i h => (carry n (p^i) (pow_pos hp.pos i)).1 (hq i h)

theorem weight_identity (n : ℕ) : weight n * bot n = top n := by
  apply Nat.div_mul_cancel
  apply (factorization_prime_le_iff_dvd (bot_pos n).ne' (top_pos n).ne').mp
  intro p hp
  have h := (facs hp n).1
  have h' : log p (5*n) ≤ log p (30*n) := Nat.log_mono_right (by omega)
  omega

theorem weight_pos (n : ℕ) : 0 < weight n := by
  by_contra! h
  have ht := weight_identity n
  rw [Nat.eq_zero_of_le_zero h, zero_mul] at ht
  exact (top_pos n).ne ht

theorem weight_le_lcm (n : ℕ) : weight n ≤ lcmUpto (30*n) := by
  apply Nat.le_of_dvd (lcmUpto_pos _)
  apply (factorization_prime_le_iff_dvd (weight_pos n).ne' (lcmUpto_ne_zero _)).mp
  intro p hp
  have h := (facs hp n).2
  rw [← weight_identity, Nat.factorization_mul (weight_pos n).ne' (bot_pos n).ne',
    Finsupp.add_apply] at h
  rw [factorization_lcmUpto _ hp]
  omega

theorem lcm_le_weight (n : ℕ) : lcmUpto (30*n) ≤ weight n * lcmUpto (5*n) := by
  have hn := Nat.mul_pos (weight_pos n) (lcmUpto_pos (5*n))
  apply Nat.le_of_dvd hn
  apply (factorization_prime_le_iff_dvd (lcmUpto_ne_zero _) hn.ne').mp
  intro p hp
  have h := (facs hp n).1
  rw [← weight_identity, Nat.factorization_mul (weight_pos n).ne' (bot_pos n).ne',
    Finsupp.add_apply] at h
  rw [Nat.factorization_mul (weight_pos n).ne' (lcmUpto_ne_zero _),
    Finsupp.add_apply, factorization_lcmUpto _ hp, factorization_lcmUpto _ hp]
  omega

end Collatz.Barrier.Strong.Pade
