import Collatz.Sum

/-!
Arithmetic induction for the moment recurrence in notes/HighMoments.md.
At any fixed depth all inputs below can be given a common denominator U.
The hypotheses on the primitive masses are supplied by the paper argument.
This file does not assume a Fourier theorem as a Lean axiom.
-/
namespace Collatz
set_option exponentiation.threshold 1024

/-- A telescoping majorant for the cumulative primitive mass.
    Index zero is a placeholder. The trivial character is counted separately. -/
theorem primitive_sum {P : Nat → Nat} {U : Nat} (zero : P 0 = 0)
    (n : Nat) (pos : 0 < n)
    (h : ∀ i < n, 0 < i → 2^22*i^7*P i ≤ U) :
    n * total P n + U ≤ n * U := by
  induction n with
  | zero => omega
  | succ t ih =>
    by_cases e : t = 0
    · simp [e,total,zero]
    have ht : 0 < t := by omega
    have a := ih ht fun i hi => h i (by omega)
    have b : t*(t+1)*P t ≤ U := by
      apply Nat.le_trans _ (h t (by omega) ht)
      apply Nat.mul_le_mul_right
      calc
        _ ≤ t*(2*t) := Nat.mul_le_mul_left _ (by omega)
        _ = 2*t^2 := by rw [Nat.pow_two]; ac_rfl
        _ ≤ 2^22*t^7 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right ht (by decide))
    have c := Nat.mul_le_mul_left (t+1) a
    rw [Nat.mul_add, Nat.mul_left_comm, Nat.succ_mul _ U,
      Nat.mul_left_comm (t+1) t U] at c
    apply Nat.le_of_mul_le_mul_left _ ht
    rw [total, Nat.mul_add, Nat.mul_add (t+1), Nat.mul_add,
      ← Nat.mul_assoc t (t+1) (P t)]
    omega

/-- Bound the product term after choosing the largest recent primitive
    mass. The inequalities use m = floor(n^(1/7)) and i >= n/3. -/
theorem decay_product {m i U n x y : Nat}
    (hm : n ≤ (2*m)^7) (hi : n ≤ 3*i)
    (hx : 2^22*m^7*x ≤ U) (hy : 2^22*i^7*y ≤ U) :
    2*2^22 * n^8 * x * y ≤ U^2 := by
  have f := Nat.mul_le_mul hm (Nat.pow_le_pow_left hi 7)
  rw [← Nat.pow_succ', Nat.mul_pow, Nat.mul_pow] at f
  calc
    _ ≤ (2*2^22)*(2^7*m^7*(3^7*i^7))*x*y :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ f))
    _ = (2*2^22*2^7*3^7)*(m^7*x*(i^7*y)) := by ac_rfl
    _ ≤ (2^22*2^22)*(m^7*x*(i^7*y)) := Nat.mul_le_mul_right _ (by decide)
    _ = (2^22*m^7*x)*(2^22*i^7*y) := by ac_rfl
    _ ≤ U^2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul hx hy

/-- Rational form of D_n <= 8/n^9 + n D_m D_i. -/
theorem decay_step {U n v x y : Nat} (pos : 0 < U) (large : 2^64 ≤ n)
    (prod : 2*2^22*n^8*x*y ≤ U^2)
    (rec : n^9*U*v ≤ 8*U^2 + n^10*x*y) :
    2^22*n^7*v ≤ U := by
  have hn : 0 < n := by omega
  have big : 2*2^22*8 ≤ n^2 :=
    Nat.le_trans (by decide) (Nat.pow_le_pow_left large 2)
  have a := Nat.mul_le_mul_left (2*2^22) rec
  rw [Nat.mul_add, show 2*2^22 * (8*U^2) = (2*2^22*8)*U^2 by ac_rfl,
      show 2*2^22 * (n^10*x*y) = n^2 * (2*2^22*n^8*x*y) by
        rw [show n^10 = n^2*n^8 from Nat.pow_add _ 2 8]
        ac_rfl] at a
  have c := Nat.le_trans a
    (Nat.add_le_add (Nat.mul_le_mul_right _ big) (Nat.mul_le_mul_left _ prod))
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos
    (Nat.mul_pos (by decide : 0 < 2) (Nat.pow_pos (n := 2) hn)) pos)
  calc
    _ = 2*2^22*(n^9*U*v) := by
      rw [show n^9 = n^2*n^7 from Nat.pow_add _ 2 7]
      ac_rfl
    _ ≤ n^2*U^2+n^2*U^2 := c
    _ = _ := by rw [← Nat.two_mul, Nat.pow_two U]; ac_rfl

/-- Up to depth N, once the previous nontrivial characters have total
    mass at most one, use a short-depth estimate or the projection bound.
    P n / U denotes the primitive moment at depth n. -/
def DecayData (P : Nat → Nat) (U N : Nat) : Prop :=
  P 0 = 0 ∧ 0 < U ∧
  ∀ n ≤ N, 0 < n → total P n ≤ U →
    (n < 8 ∧ 2^126*P n ≤ U) ∨
    (n ≤ 2^64 ∧ 2^479*P n ≤ U) ∨
    (2^64 ≤ n ∧ ∃ m < n, ∃ i < n, n ≤ (2*m)^7 ∧ n ≤ 3*i ∧
      n^9*U*P n ≤ 8*U^2 + n^10*P m*P i)

theorem primitive_decay {P : Nat → Nat} {U N : Nat} (d : DecayData P U N)
    (n : Nat) (bound : n ≤ N) (pos : 0 < n) : 2^22*n^7*P n ≤ U := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have c := primitive_sum d.1 n pos fun i hi => ih i hi (by omega)
    have h : total P n ≤ U := Nat.le_of_mul_le_mul_left (by omega) pos
    rcases d.2.2 n bound pos h with ⟨a,b⟩|⟨a,b⟩|⟨a,m,lt,i,li,hm,hi,r⟩
    · apply Nat.le_trans _ b
      apply Nat.mul_le_mul_right
      exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (show n ≤ 8 by omega) 7)) (by decide)
    · apply Nat.le_trans _ b
      apply Nat.mul_le_mul_right
      apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left a 7))
      rw [← Nat.pow_mul, ← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (by decide)
    · have mp : 0 < m := by
        apply Nat.pos_of_ne_zero
        intro e
        simp [e] at hm
        omega
      exact decay_step d.2.1 a
        (decay_product hm hi (ih m lt (by omega) mp) (ih i li (by omega) (by omega))) r

/-- Summing all the bands, including the trivial character, costs at most 2. -/
theorem moment_bounded {P : Nat → Nat} {U N : Nat} (d : DecayData P U N) :
    U + total P (N+1) ≤ 2*U := by
  have h := primitive_sum d.1 (N+1) (by omega) fun i hi =>
    primitive_decay d i (by omega)
  have e : total P (N+1) ≤ U :=
    Nat.le_of_mul_le_mul_left (by omega) (show 0 < N+1 by omega)
  omega

/-- Integer form of (27*m*n^(-3/10))^128 <= n^(-10). -/
theorem rotation_saving {n m : Nat} (large : 2^64 ≤ n) (root : m^7 ≤ n) :
    (27*m)^640 ≤ n^142 := by
  have a : 27^64 ≤ n^5 := by
    apply Nat.le_trans _ (Nat.pow_le_pow_left large 5)
    rw [← Nat.pow_mul, Nat.mul_comm 64 5, Nat.pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have b : m^640 ≤ n^92 := by
    by_cases h : m = 0
    · rw [h, Nat.zero_pow (by decide)]; exact Nat.zero_le _
    apply Nat.le_trans _ (Nat.pow_le_pow_left root 92)
    rw [← Nat.pow_mul]
    exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero h) (by decide)
  have f := Nat.mul_le_mul (Nat.pow_le_pow_left a 10) b
  rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add] at f
  rw [Nat.mul_pow]
  exact f

end Collatz
