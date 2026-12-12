import Collatz.StrongHeights
import Collatz.StrongPassRoute
import Collatz.SharpSlide

/-!
# From the blocked condition to a separated middle block
-/

namespace Collatz.Barrier.Strong

open Finset Function
open scoped Classical

/-- A blocked start keeps a large homogeneous slope throughout the excursion. -/
theorem tall_of_blocked {k m n : ℕ} (hm : 1000 ≤ m) (hk : 14000*m ≤ k)
    (hk' : k < 14000*(m+1)) (hn : n ∈ blocked k) : Tall k m n := by
  intro i hi
  obtain ⟨hmem, hp⟩ := mem_filter.mp hn
  have hle := (mem_Icc.mp hmem).2
  have hz := hp i (by omega)
  let e := i+(k-k/11750)-1
  have ho : offset i n < 2^e :=
    (short_offset i n).trans_le (three_pow (by dsimp [e]; omega))
  have hs : 2^e*2 < 3^oddInputs i n * n + offset i n := by
    rw [offset_eq, ← pow_succ, show e+1 = i+(k-k/11750) by dsimp [e]; omega, pow_add]
    exact Nat.mul_lt_mul_of_pos_left hz (by positivity)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^(k-6*m/5) by positivity)
  calc
    _ ≤ 2^e := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by dsimp [e]; omega)
    _ ≤ 3^oddInputs i n * n := by omega
    _ ≤ 3^oddInputs i n * 2^k := Nat.mul_le_mul_left _ hle
    _ = _ := by rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' (by omega)]

/-- For a regular input, the total excess bound applies at the leftmost
date of the moving block. Lower slopes supply the two other tests. -/
theorem separated {k m n : ℕ} (hm : 1000 ≤ m) (hk : 14000*m ≤ k)
    (hn : Tall k m n) (h : Regular k m n) :
    ∃ b : ℕ, 1000*m ≤ b ∧ b+1000*m ≤ k ∧ NoSmall (1000*m) (k+1000*m-b) (oddInputs (b+1000*m) n) := by
  apply slide (fun b => oddInputs (b+1000*m) n) hm hk
  · have hs := hn (1000*m+1000*m) (by omega)
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^(6*m/5) by positivity)
    rw [← pow_add]
    exact (Nat.pow_le_pow_right (by decide)
      (by omega : 1000*m+6*m/5 ≤ 1000*m+1000*m)).trans hs
  · have h₁ := h 0 (1000*m) (1000*m) (1000*m) (by omega) (by omega) le_rfl le_rfl
    rw [iterate_zero_apply] at h₁
    rw [oddInputs_add_steps, show 2078*m = 1000*m+1000*m+78*m by omega]
    exact h₁
  · rw [Nat.sub_add_cancel (by omega : 1000*m ≤ k)]
    have hs := hn k (by omega)
    by_contra! ht
    have hp : 3^oddInputs k n ≤ 2^(13920*m) := three_pow (by omega)
    have hr := hs.trans (Nat.mul_le_mul_right _ hp)
    rw [← pow_add, Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at hr
    omega
  · intro b
    rw [show b+1+1000*m = b+1000*m+1 by omega, oddInputs_add_steps (b+1000*m) 1]
    simp only [oddInputs]
    omega

end Collatz.Barrier.Strong
