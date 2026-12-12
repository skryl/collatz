import Collatz.AbsolutePrefix
import Collatz.QuadraticMerger

/-!
# From binary prefix counts to quadratic bounds on missed windows
-/

namespace Collatz

/-- A lower bound on the number of failures in every binary class
can be summed on an arbitrarily small set of fused prefixes. -/
theorem transfer_many {X N D a d : ℕ} (hN : 2^N ≤ X)
    (hm : 2^N ≤ a * count (BalancedMerger N D) (2^N))
    (hp : ∀ r : ℕ, 1 ≤ r → r ≤ 2^N →
      X / 2^N ≤ 8*d*(prefixFailures N r (X / 2^N)).card) :
    X ≤ 16*d*a*count (Misses D) X := by
  let L := X / 2^N
  let R := anchors (BalancedMerger N D) (2^N)
  have hx := Nat.lt_mul_div_succ X (Nat.two_pow_pos N)
  rw [Nat.mul_succ] at hx
  have h₁ : 1 ≤ L := (Nat.le_div_iff_mul_le (Nat.two_pow_pos N)).mpr (by simpa)
  have h₂ : 2^N ≤ 2^N*L := Nat.le_mul_of_pos_right _ h₁
  have ht : X < 2^N*L + 2^N := hx
  have hs : ∑ r ∈ R, (prefixFailures N r L).card ≤ count (Misses D) X :=
    sum_prefixFailures_le_count_misses (fun _ hr => mem_anchors.mp hr) (Nat.mul_div_le _ _)
  have hh : R.card*L ≤ 8*d*count (Misses D) X := by
    apply le_trans _ (Nat.mul_le_mul_left _ hs)
    rw [Finset.mul_sum]
    simpa only [Finset.sum_const, smul_eq_mul] using Finset.sum_le_sum
      (s:=R) (f:=fun _ => L) (g:=fun r => 8*d*(prefixFailures N r L).card)
      (fun r hr => hp r (mem_anchors.mp hr).1 (mem_anchors.mp hr).2.1)
  calc
    X ≤ 2*(2^N*L) := by omega
    _ ≤ 2*(a*R.card*L) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hm)
    _ = 2*a*(R.card*L) := by ring
    _ ≤ 2*a*(8*d*count (Misses D) X) := Nat.mul_le_mul_left _ hh
    _ = _ := by ring

end Collatz
