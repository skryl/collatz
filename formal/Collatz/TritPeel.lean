import Collatz.TritLaw

/-!
# Removing the last parity bit at a fixed ternary precision
-/

namespace Collatz.Trit

open Finset Function Barrier
open scoped Classical


def digit (u i : ℕ) : ℕ := shortcut^[u] i % 2

theorem digit_one {u i : ℕ} (h : digit u i ≠ 0) : digit u i = 1 := by
  unfold digit at *
  omega

theorem peel_inj {u m i j : ℕ} (hi : i ∈ ending (u+1) m)
    (hj : j ∈ ending (u+1) m) (he : i % 2^u = j % 2^u) : i = j := by
  obtain ⟨hi₁,hi₂⟩ := mem_filter.mp hi
  obtain ⟨hj₁,hj₂⟩ := mem_filter.mp hj
  apply Nat.ModEq.eq_of_lt_of_lt _ (mem_range.mp hi₁) (mem_range.mp hj₁)
  apply (parityWord_eq_iff _ _ _).mp
  funext t
  by_cases ht : t.val < u
  · exact congrFun ((parityWord_eq_iff u i j).mpr he) ⟨_,ht⟩
  · apply Fin.ext
    change shortcut^[t.val] i % 2 = shortcut^[t.val] j % 2
    rw [show t.val = u by omega]
    have ho : oddInputs u i = oddInputs u j := by rw [← odd_mod u i, he, odd_mod]
    rw [oddInputs_add_steps, ho] at hi₂
    rw [oddInputs_add_steps] at hj₂
    simp only [oddInputs] at hi₂ hj₂
    omega

private theorem peel_mod (u i : ℕ) :
    shortcut^[u] (i % 2^u) ≡ shortcut^[u] i [MOD 3^oddInputs u i] := by
  have h := shortcut_lift u (i % 2^u) (i / 2^u)
  rw [Nat.mod_add_div, odd_mod] at h
  rw [h, Nat.add_comm]
  exact Nat.ModEq.modulus_mul_add.symm

theorem peel_even {u m i : ℕ} (hi : i ∈ ending (u+1) m) (h : digit u i = 0) :
    i % 2^u ∈ ending u m ∧
    shortcut^[u] (i % 2^u) ≡ 2 * shortcut^[u+1] i [MOD 3^m] := by
  have ho := (mem_filter.mp hi).2
  unfold digit at h
  rw [oddInputs_add_steps] at ho
  simp only [oddInputs, h, Nat.add_zero] at ho
  refine ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)),
    (odd_mod u i).trans ho⟩, ?_⟩
  rw [iterate_succ_apply', show 2 * shortcut (shortcut^[u] i) = shortcut^[u] i by
    simp only [shortcut, h, ↓reduceIte]; omega, ← ho]
  exact peel_mod u i

theorem peel_odd {u m i : ℕ} (hi : i ∈ ending (u+1) (m+1)) (h : digit u i ≠ 0) :
    i % 2^u ∈ ending u m ∧
    3 * shortcut^[u] (i % 2^u) + 1 ≡ 2 * shortcut^[u+1] i [MOD 3^(m+1)] := by
  have ho := (mem_filter.mp hi).2
  have h₁ := digit_one h
  unfold digit at h₁
  rw [oddInputs_add_steps] at ho
  simp only [oddInputs, h₁, Nat.add_right_cancel_iff] at ho
  refine ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)),
    (odd_mod u i).trans ho⟩, ?_⟩
  rw [iterate_succ_apply',
    show 2 * shortcut (shortcut^[u] i) = 3 * shortcut^[u] i + 1 by
      simp only [shortcut, h₁, one_ne_zero, ↓reduceIte]; omega, pow_succ']
  apply Nat.ModEq.add_right 1
  rw [Nat.ModEq.mul_left_cancel_iff' (by decide : 3 ≠ 0), ← ho]
  exact peel_mod u i

theorem untrit {m c x y z : ℕ}
    (h : 3*y + 1 ≡ c*(3*z+1) + x [MOD 3^(m+1)]) :
    (x+c)%3 = 1 ∧ y ≡ c*z + (x+c)/3 [MOD 3^m] := by
  rw [pow_succ', show c*(3*z+1)+x = 3*(c*z) + (x+c) by ring] at h
  have h₀ := h.of_dvd (dvd_mul_right 3 (3^m))
  have he : (x+c)%3 = 1 := by
    change (3*y + 1)%3 = (3*(c*z) + (x+c))%3 at h₀
    omega
  refine ⟨he, Nat.ModEq.mul_left_cancel' (by decide : 3 ≠ 0) ?_⟩
  apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1)
  rw [show 3 * (c*z + (x+c)/3) + 1 = 3*(c*z) + (x+c) by
    rw [mul_add]; omega]
  exact h

theorem unit_half (m c : ℕ) : ∃ d : ℕ, 2*d ≡ c [MOD 3^m] := by
  have h : 3^m % 2 = 1 := by rw [Nat.pow_mod]; simp
  refine ⟨(3^m*(c%2) + c)/2, ?_⟩
  rw [show 2*((3^m*(c%2) + c)/2) = 3^m*(c%2)+c by
    rcases Nat.mod_two_eq_zero_or_one c with hc | hc <;> rw [hc] <;>
      simp only [mul_zero, mul_one] <;> omega]
  exact Nat.ModEq.modulus_mul_add

end Collatz.Trit
