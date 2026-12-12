import Collatz.DescentBound
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# A polylogarithmic minimum for almost every positive start

Translate the finite rank bound to arbitrary sample endpoints and the
ordinary clock. All constants and both logarithms have explicit bases.
-/

namespace Collatz.Descent

open Finset
open scoped Classical

/-- Each shortcut produces an ordinary iterate at cost at most two. -/
theorem ordinary_time (i n : ℕ) : ∃ t ≤ 2*i, collatz^[t] n = shortcut^[i] n := by
  induction i with
  | zero => exact ⟨0, by omega, rfl⟩
  | succ i ih =>
    obtain ⟨t, ht, he⟩ := ih
    rw [Function.iterate_succ_apply']
    by_cases hp : (shortcut^[i] n) % 2 = 0
    · refine ⟨t+1, by omega, ?_⟩
      rw [Function.iterate_succ_apply', he]
      simp [shortcut, collatz, hp]
    · refine ⟨t+2, by omega, ?_⟩
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', he,
        shortcut_eq_two_steps hp]

/-- The ordinary orbit stays strictly above the bound at every listed time. -/
noncomputable def ordinaryMiss (X : ℕ) : Finset ℕ :=
  (Icc 1 X).filter fun n =>
    ∀ t ≤ 256 * (X.log2 + 1), X.log2 ^ 23 < collatz^[t] n

theorem ordinaryMiss_subset {X : ℕ} (hX : 2 ≤ X) :
    ordinaryMiss X ⊆ missed (X.log2+1) (23 * X.log2.log2) := by
  have hn : X ≠ 0 := by omega
  have hl : 1 ≤ X.log2 := (Nat.le_log2 hn).mpr hX
  intro n hm
  obtain ⟨hv, hf⟩ := mem_filter.mp hm
  apply mem_filter.mpr
  constructor
  · exact mem_Icc.mpr ⟨(mem_Icc.mp hv).1,
      (mem_Icc.mp hv).2.trans ((Nat.log2_lt hn).mp (Nat.lt_succ_self _)).le⟩
  intro i hi
  obtain ⟨t, ht, he⟩ := ordinary_time i n
  rw [← he, Nat.mul_comm 23, pow_mul]
  exact (Nat.pow_le_pow_left (Nat.log2_self_le (by omega : X.log2 ≠ 0)) 23).trans_lt
    (hf t (by omega))

private theorem linear_geometric (j : ℕ) :
    (j+1 : ℝ) * (97/100 : ℝ)^j ≤ 50 * (99/100 : ℝ)^j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    have hp : (97/100:ℝ)^j ≤ (99/100:ℝ)^j :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    push_cast
    rw [pow_succ, pow_succ]
    linarith only [ih, hp, show (0:ℝ) ≤ (99/100:ℝ)^j by positivity]

/-- An explicit bound at every sample endpoint greater than one. -/
theorem ordinaryMiss_card {X : ℕ} (hX : 2 ≤ X) :
    ((ordinaryMiss X).card : ℝ) ≤
      2000000000 * (99/100 : ℝ)^X.log2.log2 * X := by
  let x := X.log2
  let j := x.log2
  have hh : X ≠ 0 := by omega
  have hx : 1 ≤ x := (Nat.le_log2 hh).mpr hX
  have hj : x < 2^(j+1) := (Nat.log2_lt (by omega : x ≠ 0)).mp (Nat.lt_succ_self _)
  have hn₁ : 128*((x:ℝ)+1)+1 ≤ 257*(2:ℝ)^j := by
    rw [pow_succ] at hj
    exact_mod_cast (show 128*(x+1)+1 ≤ 257*2^j by have := Nat.two_pow_pos j; omega)
  have hn₂ : 23*(j:ℝ)+33 ≤ 33*(j+1) := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hn₃ : (2:ℝ)^(x+1) ≤ 2 * X := by
    rw [pow_succ, mul_comm]
    exact_mod_cast Nat.mul_le_mul_left 2 (Nat.log2_self_le hh)
  have hn₄ : (2:ℝ)^j * (969/1000 : ℝ)^(23*j) ≤ (97/100:ℝ)^j := by
    rw [pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) _
  apply (Nat.cast_le (α := ℝ) |>.mpr (card_le_card (ordinaryMiss_subset hX))).trans
  apply (missed_card (x+1) (23*j)).trans
  push_cast
  calc
    _ ≤ 2112 * (257 * (2:ℝ)^j) * (33 * (j+1)) * (969/1000 : ℝ)^(23*j) * (2*X) := by
      gcongr
    _ = 35823744 * ((j+1 : ℝ) * (2^j * (969/1000 : ℝ)^(23*j))) * X := by ring
    _ ≤ 35823744 * ((j+1 : ℝ) * (97/100 : ℝ)^j) * X := by gcongr
    _ ≤ 35823744 * (50 * (99/100 : ℝ)^j) * X :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (linear_geometric j)
        (by norm_num)) (by positivity)
    _ ≤ _ := by
      change _ ≤ 2000000000 * (99/100:ℝ)^j * X
      rw [← mul_assoc]
      gcongr
      norm_num

/-- Zero exceptional natural density, including every sufficiently
large sample size and every fixed positive accuracy denominator. -/
theorem ordinaryMiss_zero_density (d : ℕ) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, d * (ordinaryMiss X).card < X := by
  by_cases hd : d = 0
  · exact ⟨1, fun X hx => by simp [hd]; omega⟩
  have hd' : (0:ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one
    (show (0:ℝ) < 1/(d * 2000000000 : ℝ) by positivity)
    (show (99/100:ℝ) < 1 by norm_num)
  refine ⟨2^((2:ℕ)^j)+2, ?_⟩
  intro X hX
  have hx : 2 ≤ X := (Nat.le_add_left 2 _).trans hX
  have hl := (Nat.le_log2 (by omega : X ≠ 0)).mpr (by omega : 2^((2:ℕ)^j) ≤ X)
  have hp : X.log2 ≠ 0 := (lt_of_lt_of_le (Nat.two_pow_pos j) hl).ne'
  have hj' := (Nat.le_log2 hp).mpr hl
  have h' := (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 99/100)
    (by norm_num) hj').trans_lt hj
  rw [lt_div_iff₀ (by positivity)] at h'
  have hxx : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have ht := mul_lt_mul_of_pos_right h' hxx
  have hb := mul_le_mul_of_nonneg_left (ordinaryMiss_card hx) hd'.le
  have hres : (d:ℝ) * (ordinaryMiss X).card < X := by linarith only [ht, hb]
  exact_mod_cast hres

end Collatz.Descent
