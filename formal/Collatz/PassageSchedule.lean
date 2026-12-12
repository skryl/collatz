import Collatz.PassageSlope

/-!
# Choosing complete binary periods for a descent step

The quotient by the combined period yields one common sample length.
After a contracting prefix, the corresponding ternary sample still
reaches the prescribed floor and has a smaller upper scale.
-/

namespace Collatz.Passage

/-- Use as many full periods as fit into the interval of length N. -/
theorem schedule (x R N k t : ℕ) (hN : 2^(x-1) ≤ N) (hu : N ≤ 2^x)
    (hk : 32 ≤ k) (hx : R + t + 2*k + 1 ≤ x) :
    ∃ M : ℕ, 2^(R+k) ≤ M ∧ 2^k*(2^t*M) ≤ N ∧ N < 2^k*(2^t*(M+1)) ∧
      ∀ g : ℕ, 5*g ≤ 3*k → 2^R ≤ 3^g*(2^t*M) ∧ 3^g*(2^t*M) ≤ 2^(x-k/32) := by
  let M := N / (2^k * 2^t)
  have hd : 0 < (2:ℕ)^k * 2^t := by positivity
  have hM : 2^(R+k) ≤ M := by
    apply (Nat.le_div_iff_mul_le hd).mpr
    rw [← pow_add, ← pow_add]
    exact (Nat.pow_le_pow_right (by decide) (by omega)).trans hN
  have hfit : 2^k*(2^t*M) ≤ N := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_div_le _ _
  have hnext : N < 2^k*(2^t*(M+1)) := by
    rw [← Nat.mul_assoc]
    exact Nat.lt_mul_div_succ N hd
  refine ⟨M, hM, hfit, hnext, ?_⟩
  intro g hg
  constructor
  · calc
      2^R ≤ 2^(R+k) := Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
      _ ≤ M := hM
      _ ≤ 2^t*M := Nat.le_mul_of_pos_left _ (by positivity)
      _ ≤ 3^g*(2^t*M) := Nat.le_mul_of_pos_left _ (by positivity)
  · have hdrop : k/32 ≤ x := (show k/32 < k by omega).le.trans (by omega)
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (k/32))
    rw [← Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le hdrop]
    exact (Nat.mul_le_mul_right _ (slope k g hg)).trans (hfit.trans hu)

end Collatz.Passage
