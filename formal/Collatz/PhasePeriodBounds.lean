import Collatz.PhaseFloor

/-!
# Two rational bounds for the lengths of a cycle

A lower bound B on all states in a cycle yields a lower bound on its
odd fraction by comparing powers of 3B+1 and 2. The opposite bound
uses only powers of 3 and 2. The two fractions selected here are
neighbors with determinant one.
-/

namespace Collatz.Phase

open Function

theorem odd_upper (B t n : ℕ) (ha : ∀ i < t, B ≤ shortcut^[i] n) :
    2^t * B^(oddInputs t n) * shortcut^[t] n ≤ (3*B+1)^(oddInputs t n) * n := by
  induction t generalizing n with
  | zero => simp [oddInputs]
  | succ t ih =>
    have hb : B ≤ n := ha 0 (by omega)
    have hl := ih (shortcut n) (fun i hi => by
      rw [← iterate_succ_apply]
      exact ha _ (by omega))
    have hs : 2 * B^(n%2) * shortcut n ≤ (3*B+1)^(n%2) * n := by
      by_cases he : n%2 = 0
      · rw [he,pow_zero,pow_zero,mul_one,one_mul]
        unfold shortcut
        rw [ite_eq_left he]
        omega
      rw [show n%2 = 1 by omega,pow_one,pow_one,mul_comm 2,mul_assoc]
      rw [show 2 * shortcut n = 3*n+1 by unfold shortcut; rw [ite_eq_right he]; omega]
      nlinarith
    rw [oddInputs,iterate_succ_apply,pow_succ,pow_add,pow_add]
    calc
      _ = 2 * B^(n%2) * (2^t * B^(oddInputs t (shortcut n)) *
          shortcut^[t] (shortcut n)) := by ring
      _ ≤ 2 * B^(n%2) * ((3*B+1)^(oddInputs t (shortcut n)) * shortcut n) :=
        Nat.mul_le_mul_left _ hl
      _ = (3*B+1)^(oddInputs t (shortcut n)) * (2 * B^(n%2) * shortcut n) := by ring
      _ ≤ (3*B+1)^(oddInputs t (shortcut n)) * ((3*B+1)^(n%2)*n) :=
        Nat.mul_le_mul_left _ hs
      _ = _ := by ring

theorem fraction_of_upper {B d n p q r s : ℕ} (hn : 0 < n) (hd : 0 < d)
    (he : shortcut^[d] n = n) (hh : 2^d * B^(oddInputs d n) ≤ (3*B+1)^(oddInputs d n))
    (hl : (3*B+1)^p < 2^q * B^p) (hu : 2^s < 3^r) :
    p*d < q * oddInputs d n ∧ s * oddInputs d n < r*d := by
  have ho : 0 < oddInputs d n := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,pow_zero,pow_zero,mul_one] at hh
    exact (one_lt_pow₀ (by decide : 1 < (2:ℕ)) hd.ne').not_ge hh
  have hb : 3^(oddInputs d n) ≤ 2^d :=
    Nat.le_of_mul_le_mul_right ((Digit.homogeneous_le d n).trans
      (Nat.mul_le_mul_left _ (le_of_eq he))) hn
  constructor
  · have h : (2^d*B^(oddInputs d n))^p < (2^q*B^p)^(oddInputs d n) := by
      apply (Nat.pow_le_pow_left hh p).trans_lt
      rw [← pow_mul,mul_comm _ p,pow_mul]
      exact Nat.pow_lt_pow_left hl ho.ne'
    rw [mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul,← pow_mul,
      mul_comm d p,mul_comm (oddInputs d n) p] at h
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      (Nat.lt_of_mul_lt_mul_right h)
  · apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    rw [pow_mul,mul_comm r,pow_mul]
    apply (Nat.pow_lt_pow_left hu ho.ne').trans_le
    rw [← pow_mul,mul_comm,pow_mul]
    exact Nat.pow_le_pow_left hb _

theorem cycle_fraction {B d n p q r s : ℕ} (hn : 0 < n) (hd : 0 < d)
    (he : shortcut^[d] n = n) (ha : ∀ i < d, B ≤ shortcut^[i] n)
    (hl : (3*B+1)^p < 2^q * B^p) (hu : 2^s < 3^r) :
    p*d < q * oddInputs d n ∧ s * oddInputs d n < r*d := by
  have hh : 2^d * B^(oddInputs d n) ≤ (3*B+1)^(oddInputs d n) :=
    Nat.le_of_mul_le_mul_right (by simpa only [he] using odd_upper B d n ha) hn
  exact fraction_of_upper hn hd he hh hl hu

theorem second_cycle_bounds {n : ℕ} (hn : 2 < n) (hp : n ∈ periodicPts shortcut) :
    let d := minimalPeriod shortcut n
    let e := minimalPeriod collatz n
    380*d < 233*e ∧ 84*e < 137*d ∧ 317 ≤ d ∧ 517 ≤ e := by
  have hn' : 0 < n := by omega
  have hf := other_disjoint hn (Cycle.minimal hp) n ⟨0,rfl⟩
  have ha (i : ℕ) (_ : i < minimalPeriod shortcut n) : 8192 ≤ shortcut^[i] n := by
    by_contra! h
    exact hf ((reaches_shortcut_iterate i n).mp
      (reaches_small (Bias.iter_pos hn' i) (by omega)))
  obtain ⟨hl,hu⟩ := cycle_fraction hn' (minimalPeriod_pos_of_mem_periodicPts hp)
    (isPeriodicPt_minimalPeriod shortcut n) ha
    (by decide : (3*8192+1)^147 < (2:ℕ)^233 * 8192^147)
    (by decide : (2:ℕ)^84 < 3^53)
  dsimp only
  rw [period_eq hn' hp]
  omega

end Collatz.Phase
