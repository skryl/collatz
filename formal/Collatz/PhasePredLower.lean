import Collatz.PhaseOrder
import Collatz.PhaseLate
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Short lists for predicting the odd count at any transient endpoint
-/

namespace Collatz.Phase

open Finset Function Clock

private theorem exp_bound : Real.exp 152 < (3:ℝ)^139 := by
  have he : Real.exp 1 < 2.719 := Real.exp_one_lt_d9.trans (by norm_num)
  have hh := pow_lt_pow_left₀ he (Real.exp_pos 1).le (by decide : (152:ℕ) ≠ 0)
  rw [← Real.exp_nat_mul] at hh
  norm_num only [Nat.cast_ofNat,mul_one] at hh
  exact hh.trans (by norm_num)

def SmallCorrection (N k n : ℕ) : Prop :=
  2^k * shortcut^[k] n < 3^(oddInputs k n+139)*N

theorem transient_small {n k : ℕ} (hn : 0 < n) (hp : shortcut^[k] n ∉ periodicPts shortcut) :
    SmallCorrection n k n := by
  let y := shortcut^[k] n
  let q := oddInputs k n
  obtain ⟨hr,hk⟩ := (shortcutVisit_le_iff y n k).mpr ⟨k,le_rfl,rfl⟩
  have he := unique_hit hp (shortcutVisit_spec hr) (show shortcut^[k] n = y from rfl) hk
  have H := first_scaled hn hr
  unfold oddVisit at H
  rw [he] at H
  obtain ⟨_,hu⟩ := H
  have h : (2:ℝ)^k*y < (3:ℝ)^(q+139)*n := by
    apply hu.trans_lt
    rw [pow_add,mul_right_comm ((3:ℝ)^q) _ (n:ℝ)]
    exact mul_lt_mul_of_pos_left exp_bound (by positivity)
  unfold SmallCorrection
  exact_mod_cast h

theorem transient_small_le {n k N : ℕ} (hn : 0 < n) (hs : n ≤ N)
    (hp : shortcut^[k] n ∉ periodicPts shortcut) : SmallCorrection N k n :=
  Nat.lt_of_lt_of_le (transient_small hn hp) (Nat.mul_le_mul_left _ hs)

theorem guess_cover (N k p : ℕ) :
    ∃ A : ℕ → Finset ℕ, (∀ y, (A y).card ≤ 139 + p) ∧ ∀ n : ℕ, 0<n → 0<N →
      N < 3^p*n → SmallCorrection N k n →
      oddInputs k n ∈ A (shortcut^[k] n) := by
  let d := fun y => Nat.log 3 (2^k*y/N)
  refine ⟨fun y => Icc (d y+1-139) (d y+p),fun y => ?_, ?_⟩
  · rw [Nat.card_Icc]
    omega
  intro n hn hn' ht hp
  let y := shortcut^[k] n
  let q := oddInputs k n
  have h₁ : 2^k*y < 3^(q+139)*N := hp
  have h₂ : 3^q*N < 3^p*(2^k*y) := by
    have hh : 3^q*n ≤ 2^k*y := Digit.homogeneous_le _ _
    apply (Nat.mul_lt_mul_of_pos_left ht (show 0 < 3^q by positivity)).trans_le
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ hh
  have h₃ : d y < q+139 := by
    apply Nat.log_lt_of_lt_pow' (by omega)
    exact (Nat.div_lt_iff_lt_mul hn').mpr h₁
  have h₄ : q < p+(d y+1) := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp
    apply Nat.lt_of_mul_lt_mul_right (a := N)
    rw [pow_add,mul_assoc]
    apply h₂.trans
    exact Nat.mul_lt_mul_of_pos_left ((Nat.div_lt_iff_lt_mul hn').mp
      (Nat.lt_pow_succ_log_self (by decide : 1 < 3) (2^k*y/N))) (by positivity)
  exact mem_Icc.mpr (show d y+1-139 ≤ q ∧ q ≤ d y+p by omega)

theorem guess_lower (N k p : ℕ) :
    ∃ A : ℕ → Finset ℕ, (∀ y, (A y).card ≤ 139 + p) ∧ ∀ n : ℕ, 0<n → n≤N →
      N < 3^p*n → shortcut^[k] n ∉ periodicPts shortcut →
      oddInputs k n ∈ A (shortcut^[k] n) := by
  obtain ⟨A,ha,hb⟩ := guess_cover N k p
  exact ⟨A,ha,fun n hn hs ht hp => hb n hn (hn.trans_le hs) ht (transient_small_le hn hs hp)⟩

end Collatz.Phase
