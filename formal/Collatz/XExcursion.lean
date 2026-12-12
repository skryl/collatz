import Collatz.XTall
import Collatz.SharpObstruction
import Collatz.BarrierSlide
import Collatz.BarrierExcursion
import Collatz.BarrierBlocks

/-!
# Separating a middle block under the adjustable slope test
-/

namespace Collatz.Barrier.Strong.X

open Finset Function
open scoped Classical

/-- The lower slope on each prefix yields a second bound for the initial numerator. -/
theorem Tall.numerator {k m G n : ℕ} (h : Tall k m G n) (u : ℕ) (hu : u ≤ k+1000*m) :
    offset u n ≤ u * 3^oddInputs u n * 2^(11*m/5+G) := by
  induction u with
  | zero => simp [offset, oddInputs]
  | succ u ih =>
    rw [offset_append, piece, odd_mod, offset_mod, oddInputs_add_steps, pow_add]
    have he : offset 1 (shortcut^[u] n) ≤ 1 := by
      rw [first_offset 0]
      simp [oddInputs, offset]
      omega
    have hb := (h u (by omega)).trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) (show oddInputs u n ≤ oddInputs u n +
        oddInputs 1 (shortcut^[u] n) by omega)))
    rw [pow_add] at hb
    apply (Nat.add_le_add (Nat.mul_le_mul_left _ (ih (by omega))) (Nat.mul_le_mul hb he)).trans
    exact le_of_eq (by ring)
private theorem slide {k m : ℕ} (s : ℕ → ℕ) (hm : 1000 ≤ m) (hk : 14000*m ≤ k)
    (hlo : 2^(1000*m) ≤ 3^(s (1000*m)))
    (hhi : 3^(s (1000*m)) ≤ 2^(2116*m))
    (hend : 8700*m ≤ s (k-1000*m))
    (hs : ∀ b, s b ≤ s (b+1) ∧ s (b+1) ≤ s b+1) :
    ∃ b, 1000*m ≤ b ∧ b+1000*m ≤ k ∧
      NoSmall (1000*m) (k+1000*m-b) (s b) := by
  refine slide_general (B := 1116*m) (A := 12276*m) (C := 7700*m)
    ?_ s (by omega) (by omega) (by omega)
    le_rfl (by omega) hlo ?_ (by omega) hs
  · intro a c u v ha hc
    exact obstruction_of_bounds 57 21 19 38 36 229 144 11 (min (a/114) (c/72))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      Pade.main_small Pade.rem_small (by omega) (by intros; omega)
  · rwa [show 1000*m+1116*m = 2116*m by omega]

/-- For a regular input, the total excess bound applies at the leftmost
date of the moving block. Lower slopes supply the two other tests. -/
theorem separated {k m G n : ℕ} (hm : 1000 ≤ m) (hk : 14000*m ≤ k)
    (hg : G ≤ 70*m) (hn : Tall k m G n) (h : Regular k m n) :
    ∃ b : ℕ, 1000*m ≤ b ∧ b+1000*m ≤ k ∧ NoSmall (1000*m) (k+1000*m-b) (oddInputs (b+1000*m) n) := by
  apply slide (fun b => oddInputs (b+1000*m) n) hm hk
  · have hs := hn (1000*m+1000*m) (by omega)
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^(11*m/5+G) by positivity)
    rw [← pow_add]
    exact (Nat.pow_le_pow_right (by decide)
      (by omega : 1000*m+(11*m/5+G) ≤ 1000*m+1000*m)).trans hs
  · have h₁ := h 0 (1000*m) (1000*m) (1000*m) (by omega) (by omega) le_rfl le_rfl
    rw [iterate_zero_apply] at h₁
    rw [oddInputs_add_steps, show 2116*m = 1000*m+1000*m+116*m by omega]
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

end Collatz.Barrier.Strong.X
