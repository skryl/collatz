import Collatz.StrongAtypicalDef
import Collatz.StrongTall
import Collatz.BarrierExcursion
import Collatz.BarrierBlocks

/-!
# Sharing the excess of two disjoint segments
-/

namespace Collatz.Barrier.Strong

open Finset Function
open scoped Classical

/-- Upper bound on growth along every suffix of the block ending at b+u. -/
def Height (n b u d : ℕ) : Prop :=
  ∀ i v : ℕ, b ≤ i → i+v = b+u → 3^oddInputs v (shortcut^[i] n) ≤ 2^(v+d)

/-- A single integer split of the joint allowance suffices for all suffixes.
At most one extra unit pays for rounding. -/
theorem heights {k m n b : ℕ} (h : Regular k m n)
    (hl : 1000*m ≤ b) (hr : b+1000*m ≤ k) :
    ∃ d ≤ 78*m, Height n 0 (1000*m) d ∧ Height n b (1000*m) (78*m+1-d) := by
  have H : Height n 0 (1000*m) (78*m) := by
    intro i v _ hi
    have hf := h i v b 0 (by omega) (by omega) (by omega) (by omega)
    simpa [oddInputs] using hf
  have hH : ∃ d, Height n 0 (1000*m) d := ⟨_, H⟩
  let d := Nat.find hH
  have hd : d ≤ 78*m := Nat.find_min' hH H
  refine ⟨d, hd, Nat.find_spec hH, ?_⟩
  intro j w hj hw
  by_cases he : d = 0
  · have hf := h 0 0 j w (by omega) (by omega) (by omega) (by omega)
    simp only [oddInputs, zero_add] at hf
    exact hf.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hne : ¬Height n 0 (1000*m) (d-1) := Nat.find_min hH (show d-1 < d by omega)
  unfold Height at hne
  push Not at hne
  obtain ⟨i,v,_,hi,hx⟩ := hne
  have hf := h i v j w (by omega) (by omega) (by omega) (by omega)
  rw [pow_add] at hf
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (v+(d-1)))
  rw [← pow_add, show v+(d-1)+(w+(78*m+1-d)) = v+w+78*m by omega]
  exact (Nat.mul_le_mul_right _ hx.le).trans hf

theorem Height.numerator {n b u d : ℕ} (h : Height n b u d) :
    offset u (shortcut^[b] n) ≤ u * 2^(u+d) := by
  induction u generalizing b with
  | zero => simp [offset, oddInputs]
  | succ u ih =>
    rw [first_offset, ← iterate_succ_apply' shortcut b n]
    have h₁ := h (b+1) u (by omega) (by omega)
    have h₂ := ih (b := b+1) (fun i v hi hv => h i v (by omega) (by omega))
    have h₃ : shortcut^[b] n % 2 ≤ 1 := by omega
    apply (Nat.add_le_add (Nat.mul_le_mul h₁ h₃) (Nat.mul_le_mul_left 2 h₂)).trans
    rw [Nat.succ_add, pow_succ]
    ring_nf
    omega

/-- The lower slope on each prefix yields a second bound for the initial numerator. -/
theorem Tall.numerator {k m n : ℕ} (h : Tall k m n) (u : ℕ) (hu : u ≤ k+1000*m) :
    offset u n ≤ u * 3^oddInputs u n * 2^(6*m/5) := by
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

end Collatz.Barrier.Strong
