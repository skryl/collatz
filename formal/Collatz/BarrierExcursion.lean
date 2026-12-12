import Collatz.BarrierResidue
import Collatz.BarrierAtypicalDef
import Collatz.BarrierPassRoute
import Collatz.BarrierObstruction
import Collatz.BarrierSlide

/-!
# Affine estimates along long excursions

For a blocked start, the lower bound on its height through the extra
time interval bounds every initial slope from below. Regularity controls
the additive numerator because each contributing letter is followed by
a short suffix. Finally these estimates verify the hypotheses of the
sliding determinant argument.
-/

namespace Collatz.Barrier

open Finset Function

private theorem first_offset (i x : ℕ) :
    offset (i+1) x = 3^oddInputs i (shortcut x) * (x%2) + 2*offset i (shortcut x) := by
  have h : 2 * shortcut x = 3^(x%2) * x + x%2 := by
    rcases Nat.mod_two_eq_zero_or_one x with h|h <;> simp [shortcut, h] <;> omega
  apply Nat.add_left_cancel (n := 3^oddInputs (i+1) x * x)
  rw [offset_eq, iterate_succ_apply, oddInputs, pow_add, pow_succ]
  linear_combination 3^oddInputs i (shortcut x) * h - 2 * offset_eq i (shortcut x)

private theorem short_offset (i x : ℕ) : offset i x < 3^i := by
  have count (j y : ℕ) : oddInputs j y ≤ j := by
    induction j generalizing y with
    | zero => simp [oddInputs]
    | succ j ih => rw [oddInputs]; specialize ih (shortcut y); omega
  induction i generalizing x with
  | zero => simp [offset, oddInputs]
  | succ i ih =>
    rw [first_offset, pow_succ]
    have h : 3^oddInputs i (shortcut x) * (x%2) ≤ 3^i :=
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (count i (shortcut x)))
        (show x % 2 ≤ 1 by omega)).trans (by simp)
    specialize ih (shortcut x)
    omega

private theorem three_pow {i j : ℕ} (h : 8*i ≤ 5*j) : 3^i ≤ 2^j := by
  apply (Nat.pow_le_pow_iff_left (show 5 ≠ 0 by decide)).mp
  rw [← pow_mul, ← pow_mul, Nat.mul_comm i 5, Nat.mul_comm j 5, pow_mul]
  calc
    _ ≤ (2^8)^i := Nat.pow_le_pow_left (by decide) _
    _ ≤ _ := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) h

/-- A blocked start keeps a large homogeneous slope throughout the excursion. -/
theorem slope {k m n : ℕ} (hm : 100 ≤ m) (hk : 20000*m ≤ k)
    (hk' : k < 20000*(m+1)) (hn : n ∈ blocked k)
    (i : ℕ) (hi : i ≤ k+1000*m) :
    2^i ≤ 3^oddInputs i n * 2^(3*m/5) := by
  obtain ⟨hmem, hp⟩ := mem_filter.mp hn
  have hle := (mem_Icc.mp hmem).2
  have hz := hp i (by omega)
  let e := i+(k-k/35000)-1
  have ho : offset i n < 2^e :=
    (short_offset i n).trans_le (three_pow (by dsimp [e]; omega))
  have hs : 2^e*2 < 3^oddInputs i n * n + offset i n := by
    rw [offset_eq, ← pow_succ, show e+1 = i+(k-k/35000) by dsimp [e]; omega, pow_add]
    exact Nat.mul_lt_mul_of_pos_left hz (by positivity)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^(k-3*m/5) by positivity)
  calc
    _ ≤ 2^e := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by dsimp [e]; omega)
    _ ≤ 3^oddInputs i n * n := by omega
    _ ≤ 3^oddInputs i n * 2^k := Nat.mul_le_mul_left _ hle
    _ = _ := by rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' (by omega)]

private theorem regular_offset {k m n : ℕ} (h : Regular k m n)
    (b u : ℕ) (hb : b+u ≤ k) (hu : u ≤ 973*m) :
    offset u (shortcut^[b] n) ≤ u * 2^(u+26*m) := by
  induction u generalizing b with
  | zero => simp [offset, oddInputs]
  | succ u ih =>
    rw [first_offset, ← iterate_succ_apply' shortcut b n]
    have h₁ := h (b+1) u (by omega) (by omega)
    have h₂ := ih (b+1) (by omega) (by omega)
    have h₃ : shortcut^[b] n % 2 ≤ 1 := by omega
    refine (Nat.add_le_add (Nat.mul_le_mul h₁ h₃) (Nat.mul_le_mul_left 2 h₂)).trans ?_
    rw [Nat.succ_add, pow_succ]
    ring_nf
    omega

/-- A regular block has enough spare binary digits in the collision argument. -/
theorem offset_small {k m n : ℕ} (hm : 100 ≤ m) (h : Regular k m n) (b : ℕ)
    (hb : b+973*m ≤ k) :
    offset (973*m) (shortcut^[b] n) ≤ 2^(1000*m-16) := by
  apply (regular_offset h b (973*m) hb le_rfl).trans
  have he : 973*m ≤ 2^(11+m/2) := by
    rw [pow_add]
    have ht := Nat.lt_two_pow_self (n := m/2)
    change 973*m ≤ 2048 * 2^(m/2)
    omega
  apply (Nat.mul_le_mul_right _ he).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- A regular blocked orbit contains a middle block with the required separation. -/
theorem has_block {k m n : ℕ} (hm : 100 ≤ m) (hk : 20000*m ≤ k)
    (hk' : k < 20000*(m+1)) (hn : n ∈ blocked k) (h : Regular k m n) :
    ∃ b, 973*m ≤ b ∧ b+973*m ≤ k ∧
      NoSmall (1000*m) (k+1000*m-b) (oddInputs (b+973*m) n) := by
  apply slide obstruction (fun b => oddInputs (b+973*m) n) (by omega) (by omega) (by omega)
  · have hs := slope hm hk hk' hn (973*m+973*m) (by omega)
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^(3*m/5) by positivity)
    rw [← pow_add]
    exact (Nat.pow_le_pow_right (by decide) (by omega : 1000*m+3*m/5 ≤ 973*m+973*m)).trans hs
  · have h₁ := h 0 (973*m) (by omega) le_rfl
    rw [iterate_zero_apply] at h₁
    have h₂ := h (973*m) (973*m) (by omega) le_rfl
    rw [oddInputs_add_steps, pow_add]
    apply (Nat.mul_le_mul h₁ h₂).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [Nat.sub_add_cancel (by omega : 973*m ≤ k)]
    have hs := slope hm hk hk' hn k (by omega)
    by_contra! ht
    have hp : 3^oddInputs k n ≤ 2^(19200*m) := three_pow (by omega)
    have hr := hs.trans (Nat.mul_le_mul_right _ hp)
    rw [← pow_add, Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at hr
    omega
  · intro b
    rw [show b+1+973*m = b+973*m+1 by omega, oddInputs_add_steps (b+973*m) 1]
    simp only [oddInputs]
    omega

end Collatz.Barrier
