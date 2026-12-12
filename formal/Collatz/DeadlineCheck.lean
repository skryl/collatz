import Collatz.DeadlineWindows
import Mathlib.Data.Nat.Sqrt

/-!
# An integer-only coverage test at a critical width
-/

namespace Collatz.Deadline

open Finset Filter Topology Collatz.Mean
open scoped Classical

def hit (z : ℕ) : ℕ → ℕ → Bool
  | 0, n => n == z
  | k+1, n => (n == z) || hit z k (collatz n)

@[simp] theorem hit_iff (z k n : ℕ) : hit z k n = true ↔ By k z n := by
  induction k generalizing n with
  | zero => simp [hit, By]
  | succ k ih =>
    rw [hit, Bool.or_eq_true, beq_iff_eq, ih]
    constructor
    · rintro (h | ⟨i,hi,he⟩)
      · exact ⟨0, by omega, h⟩
      · exact ⟨i+1, by omega, he⟩
    · rintro ⟨_ | i,hi,he⟩
      · exact Or.inl he
      · exact Or.inr ⟨i, by omega, he⟩

def checkMiss (k D n : ℕ) : Bool :=
  (List.range D).all fun i => !hit 1 k (n+i)

@[simp] theorem checkMiss_iff (k D n : ℕ) : checkMiss k D n = true ↔ Miss k D n := by
  simp [checkMiss, Miss, List.all_eq_true, Bool.eq_false_iff]

def scan (k D X : ℕ) : ℕ :=
  (List.range X).countP fun i => checkMiss k D (i+1)

theorem scan_eq (k D X : ℕ) : scan k D X = count (Miss k D) X := by
  rw [scan, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  apply Finset.card_bij (fun i _ => i + 1)
  · intro i hi
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, checkMiss_iff] at hi
    exact mem_anchors.mpr ⟨by omega, by omega, hi.2⟩
  · intro i _ j _ h
    omega
  · intro n hn
    obtain ⟨hl,hu,hm⟩ := mem_anchors.mp hn
    refine ⟨n-1, ?_, by omega⟩
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, checkMiss_iff]
    exact ⟨by omega, by rwa [Nat.sub_add_cancel hl]⟩

/-- A critical width computable from the bit length alone. -/
def width (X : ℕ) : ℕ := 2 ^ Nat.sqrt X.log2

theorem width_pos (X : ℕ) : 1 ≤ width X := Nat.two_pow_pos _

theorem width_le (X : ℕ) : width X ≤ criticalWidth 1 X := by
  by_cases hx : X = 0
  · subst X
    exact criticalWidth_pos (by norm_num) 0
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hu : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hl := Real.log_le_log (by positivity : 0 < (2:ℝ)^X.log2)
    (by exact_mod_cast Nat.log2_self_le hx : (2:ℝ)^X.log2 ≤ X)
  rw [Real.log_pow] at hl
  have hs : (Nat.sqrt X.log2 : ℝ)^2 ≤ X.log2 := by
    rw [sq]
    exact_mod_cast Nat.sqrt_le X.log2
  have he : (Nat.sqrt X.log2 : ℝ) * Real.log 2 ≤ Real.sqrt (Real.log X) := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow]
    exact (mul_le_mul hs (by nlinarith : Real.log 2 ^ 2 ≤ Real.log 2)
      (sq_nonneg _) (by positivity)).trans hl
  unfold width criticalWidth
  apply Nat.le_floor
  rw [one_mul, Nat.cast_pow, Nat.cast_ofNat]
  simpa only [Real.exp_nat_mul, Real.exp_log (show (0:ℝ)<2 by norm_num)] using
    Real.exp_le_exp.mpr he

theorem integer_iff {k : ℕ → ℕ} (hk : Captures k) :
    (∀ d N : ℕ, ∃ X ≥ N, d * scan (k X) (width X) X < X) ↔ Conjecture := by
  simp only [scan_eq]
  constructor
  · intro h
    apply (critical_iff (by norm_num : (0:ℝ) < 1) hk).mp
    intro d N
    obtain ⟨X,hX,hb⟩ := h d N
    refine ⟨X,hX,lt_of_le_of_lt (Nat.mul_le_mul_left _ ?_) hb⟩
    apply count_mono
    intro n _ _ h i hi
    exact h i (hi.trans_le (width_le X))
  intro hc d N
  obtain ⟨N₀,hN⟩ := full_of_conjecture width_pos hk hc d
  exact ⟨N + N₀, by omega, hN _ (by omega)⟩

theorem integer_209_iff :
    (∀ d N : ℕ, ∃ X ≥ N, d * scan (time X) (width X) X < X) ↔ Conjecture :=
  integer_iff (fixed_late 1)

set_option maxRecDepth 2000 in
example : scan 20 4 64 = 1 := by decide +kernel

set_option maxRecDepth 2000 in
example : scan (time 64) (width 64) 64 = 0 := by decide +kernel

end Collatz.Deadline
