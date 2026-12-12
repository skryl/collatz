import Collatz.SharpObstruction

/-!
# Weighted integer bounds for the two Padé coefficients

The binomial weights on the main term and remainder are independent.
The final two lemmas reduce bounds at every scale to tests at scale one.
-/

open Finset

namespace Collatz.Barrier.Strong.Pade

private theorem choose_pair {r t : ℕ} (A B : ℕ) :
    (r+t).choose r * A^r * B^t ≤ (A+B)^(r+t) := by
  rw [add_pow]
  have h := single_le_sum (f := fun i => A^i * B^(r+t-i) * ((r+t).choose i : ℕ))
    (fun _ _ => Nat.zero_le _) (show r ∈ range (r+t+1) from mem_range.mpr (by omega))
  rw [Nat.add_sub_cancel_left] at h
  exact le_trans (by apply le_of_eq; ring) h

private theorem main_row {i r s : ℕ} (hi : i ≤ s) (A B : ℕ) :
    (r+s-i).choose r * 8^(s-i) * (A^r*B^s) * (8*(A+B))^i ≤
      (A+B)^(r+s) * 8^s * B^i := by
  calc
    _ = ((r+(s-i)).choose r * A^r * B^(s-i)) * (A+B)^i * 8^s * B^i := by
      rw [show r+s-i = r+(s-i) by omega, mul_pow,
        show B^s = B^(s-i) * B^i by rw [← pow_add, Nat.sub_add_cancel hi],
        show (8:ℕ)^s = 8^(s-i) * 8^i by rw [← pow_add, Nat.sub_add_cancel hi]]
      ring
    _ ≤ (A+B)^(r+(s-i)) * (A+B)^i * 8^s * B^i :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (choose_pair A B)))
    _ = _ := by rw [← pow_add, show r+(s-i)+i = r+s by omega]

/-- A weighted upper bound on the main coefficient. -/
theorem weighted_main (N r s A B : ℕ) :
    mainPart N r s * (A^r*B^s * (8*(A+B))^N) ≤
      (A+B)^(r+s) * 8^s * (B+8*(A+B))^N := by
  unfold mainPart
  rw [add_pow B, Finset.sum_mul, Finset.mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hi' := mem_range.mp hi
  simp only [Nat.cast_id]
  split
  · next h =>
      calc
        _ = ((r+s-i).choose r * 8^(s-i) * (A^r*B^s) * (8*(A+B))^i) *
              (8*(A+B))^(N-i) * N.choose i := by
          conv_lhs => rhs; rhs; rw [show N = i+(N-i) by omega, pow_add]
          ring
        _ ≤ _ := by
          rw [← mul_assoc _ _ (N.choose i), ← mul_assoc _ (B^i)]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (main_row h A B))
  · simp

/-- A single comparison suffices to bound the main term at all scales. -/
theorem main_all {N r s q M A B : ℕ} (ha : 0 < A) (hb : 0 < B)
    (h : 2^M * ((A+B)^(r+s) * 8^s * (B+8*(A+B))^N) ≤
      9^q * (A^r*B^s * (8*(A+B))^N)) (l : ℕ) :
    2^(M*l) * mainPart (N*l) (r*l) (s*l) ≤ 9^(q*l) := by
  apply Nat.le_of_mul_le_mul_right _
    (show 0 < A^(r*l)*B^(s*l) * (8*(A+B))^(N*l) by positivity)
  rw [mul_assoc]
  apply (Nat.mul_le_mul_left _ (weighted_main _ _ _ _ _)).trans
  rw [← Nat.add_mul]
  simp only [pow_mul, ← mul_pow]
  exact Nat.pow_le_pow_left h _

/-- A single comparison suffices to bound the remainder at all scales. -/
theorem rem_all {N r s p E a : ℕ} (ha : 0 < a)
    (h : 2^E * (a+1+8)^N ≤ 8^p * ((a+1)^s*a^r)) (l : ℕ) :
    2^(E*l) * remainder (N*l) (r*l) (s*l) ≤ 8^(p*l) := by
  apply Nat.le_of_mul_le_mul_right _
    (show 0 < (a+1)^(s*l) * a^(r*l) by positivity)
  rw [mul_assoc]
  apply (Nat.mul_le_mul_left _ (rem_bound _ _ _ _)).trans
  simp only [pow_mul, ← mul_pow]
  exact Nat.pow_le_pow_left h _

end Collatz.Barrier.Strong.Pade
