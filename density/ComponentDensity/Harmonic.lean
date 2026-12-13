import ComponentDensity.Bridge

/-!
# The ordinary harmonic subseries and the integer test

Use 1/(n+1) to include the index zero without any special case.
For P a set of labels compare two successive dyadic partial sums
with the exact count of P in the intervening block.
-/
namespace Collatz
open Finset
open scoped Classical

noncomputable def reciprocal (P : ℕ → Prop) (n : ℕ) : ℝ :=
  if P n then 1 / ((n:ℝ)+1) else 0

theorem reciprocal_nonneg (P : ℕ → Prop) (n : ℕ) : 0 ≤ reciprocal P n := by
  unfold reciprocal
  split <;> positivity

private theorem tally_real (P : ℕ → Prop) (a n : ℕ) :
    (tally P a n : ℝ) = ∑ i ∈ range n, if P (a+i) then (1:ℝ) else 0 := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    rw [tally_add P a n 1, tally_one, sum_range_succ, Nat.cast_add, ih]
    split <;> simp_all

private theorem block_bounds (P : ℕ → Prop) (a n : ℕ) :
    (tally P a n : ℝ) ≤ ((a:ℝ)+n) * (∑ i ∈ range n, reciprocal P (a+i)) ∧
      (a:ℝ) * (∑ i ∈ range n, reciprocal P (a+i)) ≤ (tally P a n : ℝ) := by
  rw [tally_real,mul_sum,mul_sum]
  constructor
  · apply sum_le_sum
    intro i hi
    unfold reciprocal
    split
    · rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity), one_mul]
      exact_mod_cast Nat.add_lt_add_left (mem_range.mp hi) a
    · simp
  · apply sum_le_sum
    intro i _
    unfold reciprocal
    split
    · rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),one_mul]
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) i]
    · simp

private theorem dyadic_compare (P : ℕ → Prop) (k : ℕ) :
    (dyadicCost P 0 1 k : ℝ) + tally P 0 (2^k) ≤
      2*(2:ℝ)^k*(∑ n ∈ range (2^k), reciprocal P n) ∧
    (2:ℝ)^k*(∑ n ∈ range (2^k), reciprocal P n) ≤
      (2:ℝ)^k + 2*dyadicCost P 0 1 k := by
  induction k with
  | zero =>
    by_cases h : P 0 <;> norm_num [dyadicCost,tally_one,reciprocal,h]
  | succ k ih =>
    obtain ⟨hl,hu⟩ := block_bounds P (2^k) (2^k)
    obtain ⟨hi,hj⟩ := ih
    have hp : (0:ℝ) ≤ tally P 0 (2^k) := by positivity
    rw [dyadicCost, Nat.mul_zero,Nat.mul_one,show (2:ℕ)^(k+1)=2^k+2^k by
      rw [Nat.pow_succ]; omega, tally_add, Nat.zero_add, sum_range_add, pow_succ]
    push_cast at hl hu ⊢
    constructor <;> linarith only [hi,hj,hp,hl,hu]

/-- Exact equivalence of the elementary integer condition and
summability of the ordinary nonnegative real series. -/
theorem harmonicFinite_iff (P : ℕ → Prop) : HarmonicFinite P ↔ Summable (reciprocal P) := by
  constructor
  · rintro ⟨C,h⟩
    apply summable_of_sum_range_le (c := 1+2*C) (reciprocal_nonneg P)
    intro n
    have he : (dyadicCost P 0 1 n : ℝ) ≤ C*(2:ℝ)^n := by exact_mod_cast h n
    have hf := (dyadic_compare P n).2
    refine le_trans (sum_le_sum_of_subset_of_nonneg
      (range_mono (Nat.le_of_lt (Nat.lt_two_pow_self (n := n))))
      (fun i _ _ => reciprocal_nonneg P i)) ?_
    apply le_of_mul_le_mul_left _ (by positivity : 0<(2:ℝ)^n)
    linarith only [hf,he]
  · intro h
    obtain ⟨C,hC⟩ := exists_nat_gt (2*∑' n, reciprocal P n)
    refine ⟨C,?_⟩
    intro k
    have ha := (dyadic_compare P k).1
    have hb := h.sum_le_tsum (range (2^k)) (fun n _ => reciprocal_nonneg P n)
    have hc := mul_le_mul_of_nonneg_right hC.le (by positivity : 0≤(2:ℝ)^k)
    have hd := mul_le_mul_of_nonneg_left hb (by positivity : 0≤2*(2:ℝ)^k)
    have he : (0:ℝ) ≤ tally P 0 (2^k) := by positivity
    have g : (dyadicCost P 0 1 k : ℝ) ≤ C*(2:ℝ)^k := by linarith only [ha,hc,hd,he]
    exact_mod_cast g

end Collatz
