import Collatz.Columns

/-!
The all-one word gives both a rank witness and an obstruction to using
a short time horizon, even when the input is a finite positive integer.
-/
namespace Collatz

theorem odds_mono (n : Nat) {a b : Nat} (h : a ≤ b) : odds n a ≤ odds n b := by
  induction b with
  | zero => simp [show a = 0 by omega]
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hl
    · exact Nat.le_refl _
    rw [odds]
    have := ih (by omega)
    omega

theorem all_ones {n j : Nat} (h : 2^j ∣ n+1) : odds n j = j := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih =>
    have a : 2 ∣ n+1 := Nat.dvd_trans (by rw [Nat.pow_succ]; exact Nat.dvd_mul_left _ _) h
    have o : n%2 = 1 := by omega
    have e : 2^j ∣ step n+1 := by
      obtain ⟨z, hz⟩ := h
      rw [Nat.pow_succ, Nat.mul_right_comm] at hz
      refine ⟨3*z, ?_⟩
      rw [Nat.mul_left_comm]
      simp [step, o]
      omega
    have eq (t : Nat) : odds n (t+1) = n%2 + odds (step n) t := by
      induction t with
      | zero => simp [odds, orbit, run]
      | succ t h' => rw [odds, h', orbit, run_first, odds, Nat.add_assoc]
    rw [eq, ih e, o, Nat.add_comm]

theorem all_ones_safe {n a k : Nat} (h : 2^a ∣ n+1) (hk : 2^k ≤ 3^a) : Safe n k := by
  intro j hj
  by_cases e : j ≤ a
  · rw [all_ones (Nat.dvd_trans (Nat.pow_dvd_pow _ e) h)]
    exact Nat.pow_le_pow_left (by decide) _
  · have g := odds_mono n (Nat.le_of_not_ge e)
    rw [all_ones h] at g
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) hj)
      (Nat.le_trans hk (Nat.pow_le_pow_right (by decide) g))

theorem mersenne_safe (L : Nat) {k : Nat} (h : 2^k ≤ 3^L) :
    Safe (2^L-1) k :=
  all_ones_safe (by rw [Nat.sub_add_cancel (Nat.two_pow_pos L)]; exact Nat.dvd_refl _) h

theorem horizon_lower {L k : Nat} (hL : 2 ≤ L) (hz : Z L k = 0) :
    3^L < 2^k := by
  apply Nat.lt_of_not_ge
  intro h
  have e : 2^L = 2^(L-1) + 2^(L-1) := by
    simpa [Nat.sub_add_cancel (show 1 ≤ L by omega)] using Nat.two_pow_succ (L-1)
  have := Nat.two_pow_pos (L-1)
  obtain ⟨j, hj, he⟩ := (Z_zero L k hL).mp hz (2^L-1) (by omega) (by omega)
  exact Nat.not_lt_of_ge (safe_alive (mersenne_safe L h) j hj) he

theorem zero_orbit (k : Nat) : orbit 0 k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => change step (orbit 0 k) = 0; rw [ih]; rfl

/-- A unit determinant minor, without a gap assumption. -/
theorem two_column_witness {k q : Nat} (hk : 0 < k) (hq : 0 < q) :
    column k 0 0 = 1 ∧ column k q 0 = 0 ∧
    column k 0 (2^k-1) = 1 ∧ column k q (2^k-1) = 1 := by
  have a := mersenne_safe k (Nat.pow_le_pow_left (show 2 ≤ 3 by decide) k)
  refine ⟨(weight_one _ _).mpr ?_, (weight_zero _ _).mpr ?_,
    (weight_one _ _).mpr (safe_alive ((safe_lift _ _ _).mpr a)),
    (weight_one _ _).mpr (safe_alive ((safe_lift _ _ _).mpr a))⟩
  · simp [Alive]
  · refine ⟨1, hk, ?_⟩
    have h : 0 < 2^k*q := Nat.mul_pos (Nat.two_pow_pos _) hq
    have d : 2 ∣ 2^k * q :=
      Nat.dvd_trans (Nat.pow_dvd_pow 2 hk) (Nat.dvd_mul_right _ _)
    change step (0 + 2^k*q) < _
    have e : (0 + 2^k * q) % 2 = 0 := by omega
    rw [step, ite_eq_left e]
    omega

end Collatz
