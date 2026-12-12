import Collatz.ForcedDyadic
import Collatz.ForcedStartup

/-!
# Four extra bits on more than one depth in fifty-nine
-/

namespace Collatz.Carry.Forced

open Finset Function Filter Topology
open scoped Classical

private def initial : ℕ → ℕ
  | 0 => 0
  | n+1 => (3*initial n+1)/2+1

private theorem startup (n : ℕ) : envelope n ≤ initial n * 2^worst n := by
  induction n with
  | zero => simp [envelope]
  | succ n ih =>
    have hh : 3*initial n+2 ≤ 2*initial (n+1) := by rw [initial]; omega
    have hp := Nat.pow_le_pow_right (n := 2) (by decide) (cost_strict n)
    rw [pow_succ] at hp
    rw [envelope]
    nlinarith only [ih,Nat.mul_le_mul_left (initial n) hp,
      Nat.mul_le_mul_right (2^worst (n+1)) hh]

private theorem initial_small {n : ℕ} (hn : n ≤ 5) : envelope n < 32*2^worst n := by
  have hs : initial n < 32 := by interval_cases n <;> decide +kernel
  exact (startup n).trans_lt (Nat.mul_lt_mul_of_pos_right hs (by positivity))

/-- Number of depths from one through N for which the whole inverse
search can be performed within four bits of the least worst time. -/
noncomputable def fourCount (N : ℕ) : ℕ :=
  ((range N).filter fun n => bitsNeeded (n+1) ≤ worst (n+1) + 4).card

theorem four_initial {N : ℕ} (hN : N ≤ 5) : fourCount N = N := by
  unfold fourCount
  rw [filter_eq_self.mpr _,card_range]
  intro n hn
  exact four_of_small (initial_small ((mem_range.mp hn).trans_le hN))

private noncomputable def cap (n : ℕ) := max (envelope n) (32*2^worst n)

private theorem cap_lo (n : ℕ) : 32*2^worst n ≤ cap n := le_max_right _ _
private theorem cap_hi (n : ℕ) : envelope n ≤ cap n := le_max_left _ _

private theorem cap_step (n : ℕ) (hn : 5 ≤ n) :
    (cap (n+1) ≤ 8*cap n ∧ fourCount (n+1) = fourCount n+1) ∨
    (cap (n+1) ≤ dyadic (cap n) ∧ fourCount (n+1) = fourCount n) := by
  have hu := cap_hi n
  have hl := cap_lo n
  by_cases h : bitsNeeded (n+1) ≤ worst (n+1)+4
  · left
    refine ⟨?_,by simp [fourCount,range_add_one,filter_insert,h]⟩
    have he := Nat.pow_le_pow_right (n := 2) (by decide) (cost_three (by omega : 1 ≤ n))
    rw [pow_add] at he
    apply max_le
    · rw [envelope]
      omega
    · omega
  · right
    refine ⟨?_,by simp [fourCount,range_add_one,filter_insert,h]⟩
    have he : 32*2^worst (n+1) ≤ envelope (n+1) := le_of_not_gt (mt four_of_small h)
    rw [cap,max_eq_left he,envelope]
    rw [envelope] at he
    exact (show 3*envelope n + 2^worst (n+1) ≤ 3*cap n + 2^worst (n+1) by omega).trans
      (dyadic_step (by omega))

theorem four_price {N : ℕ} (hN : 5 ≤ N) :
    55*worst N ≤ 89*N + 76*fourCount N := by
  have h₅ : cap 5 ≤ 32*2^14 := by
    rw [cap,max_eq_right (initial_small (le_refl 5)).le]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) cost_five)
  exact dyadic_count cap fourCount h₅ (four_initial le_rfl) cap_step hN (cap_lo N)

/-- Positive lower proportion at every finite depth. -/
theorem four_bits {N : ℕ} (hN : 0 < N) : N < 59 * fourCount N := by
  rcases le_total N 5 with h | h
  · rw [four_initial h]
    omega
  · have := cost_rate N hN
    have := four_price h
    omega

end Collatz.Carry.Forced
