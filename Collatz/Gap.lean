import Collatz.Power
import Collatz.Obstruction

/-!
Apply the power certificate to the high-part cut. The numerical range is
on time, not on the starting integer. The proof covers all starts at once.
-/
namespace Collatz

theorem linear_lt_pow {c u t : Nat} (hu : 0 < u) (ha : c*u < 2^u) (h : u ≤ t) :
    c*t < 2^t := by
  induction t with
  | zero => omega
  | succ t ih =>
    rcases Nat.eq_or_lt_of_le h with rfl|hl
    · exact ha
    have a := ih (by omega)
    have b := Nat.mul_le_mul_left c (show 1 ≤ t by omega)
    rw [Nat.two_pow_succ, Nat.mul_add, Nat.mul_one]
    omega

theorem gap_of_separation {s t q : Nat} (he : 3^s < (3*q)*(2^t-3^s))
    (h : (3*q+1)*t < 2^t) : t < 2^t - 3^s := by
  have a := Nat.pow_pos (a := 3) (n := s) (by decide)
  have b : 3^s < 2^t := by
    apply Nat.lt_of_not_ge
    intro hg
    rw [Nat.sub_eq_zero_of_le hg, Nat.mul_zero] at he
    omega
  apply Nat.lt_of_not_ge
  intro hh
  have d := Nat.mul_le_mul_left (3*q) hh
  rw [Nat.add_mul, Nat.one_mul] at h
  omega

def tinyCheck (t s : Nat) : Bool := decide (3^s < 2^t → s ≤ 2^t - 3^s)

theorem tiny_gap {s t : Nat} (ht : t < 12) (hs : s ≤ t) (h : 3^s < 2^t) :
    s ≤ 2^t - 3^s := by
  have cert : (List.range 12).all (fun i => (List.range (i+1)).all (tinyCheck i)) = true := by
    decide +kernel
  have row := List.all_eq_true.mp cert t (List.mem_range.mpr ht)
  have cell := List.all_eq_true.mp row s (List.mem_range.mpr (by omega))
  exact of_decide_eq_true cell h

theorem strong_gap_limit {s t : Nat} (ht : t ≤ limit) (hs : s ≤ t) (h : 3^s < 2^t) :
    s ≤ 2^t - 3^s := by
  by_cases small : t < 12
  · exact tiny_gap small hs h
  by_cases mid : t < 64
  · have he := separation (by decide : 0 < 64) (by decide : 0 < 84)
      (by decide : 2^84 ≤ 3^53) (by decide) (by omega : t ≤ 64) h
    have hh := linear_lt_pow (by decide : 0 < 12)
      (by decide : (3*84+1)*12 < 2^12) (by omega : 12 ≤ t)
    exact Nat.le_trans hs (Nat.le_of_lt (gap_of_separation he hh))
  have hh := linear_lt_pow (by decide : 0 < 64)
    (by decide : (3*denominator+1)*64 < 2^64) (by omega : 64 ≤ t)
  exact Nat.le_trans hs (Nat.le_of_lt (gap_of_separation (separation_limit ht h) hh))

theorem gap_limit {k : Nat} (hk : k ≤ limit) : Gap k := by
  intro t ht s hs hd
  have := strong_gap_limit (Nat.le_trans ht hk) hs hd
  omega

/-- The full cut has just the zero column and the common positive column.
    Together with two_column_witness this gives rank two for 1 ≤ k ≤ 10^15. -/
theorem two_columns {k : Nat} (hk : k ≤ 1000000000000000) (q r : Nat) :
    column k q r = column k (min q 1) r := by
  by_cases h : q = 0
  · simp [h]
  rw [Nat.min_eq_right (by omega : 1 ≤ q)]
  have e := (positive_column (gap_limit hk) r (by omega : 0 < q)).trans
    (positive_column (gap_limit hk) r (by decide : 0 < 1)).symm
  unfold column at *
  have := weight_binary (r+2^k*q) k
  have := weight_binary (r+2^k*1) k
  omega

/-- Every exception in the zero column must also have a linearly bounded input. -/
theorem small_exception {n k : Nat} (hk : k ≤ limit) (ha : Alive n k) (hf : ¬ Safe n k) :
    n < k * denominator := by
  obtain ⟨t, ht, hd, he⟩ := survival_obstruction ha hf
  have a := separation_limit (Nat.le_trans ht hk) hd
  have b := Nat.le_trans (odds_le n t) ht
  have c : 0 < k := by
    cases k with
    | zero => simp [Safe, odds] at hf
    | succ => omega
  have u := Nat.mul_lt_mul_of_lt_of_le a b c
  rw [Nat.mul_comm _ (odds n t), Nat.mul_comm _ k] at u
  apply Nat.lt_of_mul_lt_mul_left (a := 3*(2^t-3^(odds n t)))
  calc
    _ = 3*((2^t - 3^(odds n t))*n) := Nat.mul_assoc _ _ _
    _ < k * (3 * denominator * (2^t - 3^(odds n t))) := Nat.lt_of_le_of_lt he u
    _ = _ := by ac_rfl

end Collatz
