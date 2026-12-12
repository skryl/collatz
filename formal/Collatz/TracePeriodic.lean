import Collatz.TraceCapped
import Mathlib.Data.Nat.ModEq

/-!
# The full inverse law by periodic grouping

At depth t+1, retain the first P = 2 * 3^(t+1) inverse exponents.
A shift by P leaves the test modulo three and the child modulo 3^t
unchanged, multiplying the contribution by 2^(-P). Dividing the block
sum by 1 - 2^(-P) therefore gives a finite formula for the full law.
-/

namespace Collatz.Trace

open Finset

def gapPeriod (t : ℕ) : ℕ := 2 * 3 ^ (t + 1)

theorem gapPeriod_pos (t : ℕ) : 0 < gapPeriod t := by
  unfold gapPeriod
  positivity

private theorem two_pow_aux (n : ℕ) : ∃ k : ℕ, 2 ^ (2 * 3 ^ n) = 1 + 3 ^ (n+1) * k := by
  induction n with
  | zero => exact ⟨1, by decide⟩
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨k * (1 + 3 * (3 ^ n * k) + 3 * (3 ^ n * k) ^ 2), ?_⟩
    rw [pow_succ 3 n, ← mul_assoc, pow_mul, hk]
    rw [pow_succ 3 (n+1), pow_succ 3 n]
    ring

theorem two_pow_gapPeriod (t : ℕ) : 2 ^ gapPeriod t ≡ 1 [MOD 3 ^ (t+1)] := by
  obtain ⟨k, hk⟩ := two_pow_aux (t+1)
  rw [gapPeriod, hk, pow_succ 3 (t+1), mul_assoc]
  exact Nat.add_modulus_mul_modEq_iff.mpr (Nat.ModEq.refl _)

private theorem same_child {n u v : ℕ} (h : u ≡ v [MOD 3 ^ (n+1)]) :
    u % 3 = v % 3 ∧ (u - 1) / 3 ≡ (v - 1) / 3 [MOD 3 ^ n] ∨
    u % 3 = v % 3 ∧ u % 3 ≠ 1 := by
  rw [pow_succ'] at h
  have hc : u % 3 = v % 3 := h.of_mul_right (3 ^ n)
  by_cases hu : u % 3 = 1
  · left
    refine ⟨hc, Nat.ModEq.mul_left_cancel' (by decide : 3 ≠ 0) ?_⟩
    apply Nat.ModEq.add_right_cancel' 1
    rwa [show 3 * ((u - 1) / 3) + 1 = u by omega,
         show 3 * ((v - 1) / 3) + 1 = v by omega]
  · exact Or.inr ⟨hc, hu⟩

noncomputable def fullW : ℕ → ℕ → ℝ
  | 0, _ => 1
  | t+1, m => (∑ b ∈ Icc 1 (gapPeriod t), contribution (fullW t) m b) /
                (1 - ((2 : ℝ) ^ gapPeriod t)⁻¹)

@[simp] theorem fullW_zero (m : ℕ) : fullW 0 m = 1 := by rw [fullW]

theorem fullW_modEq (t : ℕ) {m m' : ℕ} (h : m ≡ m' [MOD 3 ^ t]) :
    fullW t m = fullW t m' := by
  induction t generalizing m m' with
  | zero => simp
  | succ t ih =>
    rw [fullW, fullW]
    congr 1
    apply sum_congr rfl
    intro b _
    rcases same_child (h.mul_left (2 ^ b)) with ⟨hc, he⟩ | ⟨hc, he⟩
    · rw [contribution, contribution, hc, ih he]
    · simp only [contribution, ← hc, ite_eq_right he]

theorem contribution_period (t m a : ℕ) :
    contribution (fullW t) m (gapPeriod t + a) =
    ((2 : ℝ) ^ gapPeriod t)⁻¹ * contribution (fullW t) m a := by
  have h : 2 ^ (gapPeriod t + a) * m ≡ 2 ^ a * m [MOD 3 ^ (t+1)] := by
    rw [pow_add 2]
    simpa only [one_mul] using ((two_pow_gapPeriod t).mul_right (2 ^ a)).mul_right m
  rcases same_child h with ⟨hc, he⟩ | ⟨hc, he⟩
  · rw [contribution, contribution, hc, fullW_modEq t he]
    split
    · rw [pow_add, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
      ring
    · simp
  · simp only [contribution, ← hc, ite_eq_right he, mul_zero]


private theorem sum_one_succ (f : ℕ → ℝ) (k : ℕ) :
    (∑ b ∈ Icc 1 (k+1), f b) = (∑ b ∈ Icc 1 k, f b) + f (k+1) := by
  have hs : Icc 1 (k+1) = insert (k+1) (Icc 1 k) := by
    ext b
    simp only [mem_insert, mem_Icc]
    omega
  rw [hs, sum_insert (by simp), add_comm]

private theorem sum_shift (f : ℕ → ℝ) {P : ℕ} {q : ℝ}
    (h : ∀ a, f (P + a) = q * f a) (k : ℕ) :
    (∑ b ∈ Icc 1 (P + k), f b) =
      (∑ b ∈ Icc 1 P, f b) + q * (∑ b ∈ Icc 1 k, f b) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, sum_one_succ, sum_one_succ f k, ih, Nat.add_assoc, h]
    ring

private theorem denominator_pos (t : ℕ) : 0 < 1 - ((2 : ℝ) ^ gapPeriod t)⁻¹ := by
  have hp := pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) (gapPeriod_pos t)
  rw [pow_zero] at hp
  exact sub_pos.mpr (inv_lt_one_of_one_lt₀ hp)

theorem fullW_nonneg (t m : ℕ) : 0 ≤ fullW t m := by
  induction t generalizing m with
  | zero => simp
  | succ t ih =>
    rw [fullW]
    exact div_nonneg (sum_nonneg fun b _ => contribution_nonneg ih m b)
      (denominator_pos t).le

/-- Exact residual after k complete periods of ungrouped exponents. -/
theorem fullW_remainder (t m k : ℕ) :
    fullW (t+1) m - (∑ b ∈ Icc 1 (gapPeriod t * k), contribution (fullW t) m b) =
      (((2 : ℝ) ^ gapPeriod t)⁻¹) ^ k * fullW (t+1) m := by
  have he : (∑ b ∈ Icc 1 (gapPeriod t), contribution (fullW t) m b) =
      fullW (t+1) m * (1 - ((2 : ℝ) ^ gapPeriod t)⁻¹) := by
    rw [fullW, div_mul_cancel₀ _ (denominator_pos t).ne']
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Nat.add_comm (gapPeriod t * k),
      sum_shift _ (contribution_period t m), he, pow_succ]
    linear_combination ((2 : ℝ) ^ gapPeriod t)⁻¹ * ih

/-- Keeping any initial finite set of consecutive gaps starting at one
can only decrease the one-step transfer. -/
theorem fullW_dominates (K t m : ℕ) :
    (∑ b ∈ Icc 1 K, contribution (fullW t) m b) ≤ fullW (t+1) m := by
  have hK : K ≤ gapPeriod t * K := by
    simpa only [one_mul] using Nat.mul_le_mul_right K (show 1 ≤ gapPeriod t from gapPeriod_pos t)
  have hs : Icc 1 K ⊆ Icc 1 (gapPeriod t * K) :=
    fun _ hb => mem_Icc.mpr ⟨(mem_Icc.mp hb).1, (mem_Icc.mp hb).2.trans hK⟩
  apply le_trans (sum_le_sum_of_subset_of_nonneg hs
    (fun b _ _ => contribution_nonneg (fullW_nonneg t) m b))
  rw [← sub_nonneg, fullW_remainder]
  exact mul_nonneg (by positivity) (fullW_nonneg _ _)


theorem fullW_pos (t : ℕ) {m : ℕ} (hm : Valid m) : 0 < fullW t m :=
  dominates_pos fullW_zero (fullW_dominates 4) le_rfl t hm

/-- Positivity is a property of the residue, without an oddness hypothesis. -/
theorem fullW_unit_pos (t : ℕ) {m : ℕ} (hm : m % 3 ≠ 0) : 0 < fullW t m := by
  by_cases ho : m % 2 = 1
  · exact fullW_pos t (m := m) ⟨by omega, ho, hm⟩
  have h3 : 3 ^ (t+1) ≡ 0 [MOD 3] := by rw [pow_succ]; simp [Nat.ModEq]
  have h2 : 3 ^ (t+1) ≡ 1 [MOD 2] := by
    simpa only [one_pow] using (show 3 ≡ 1 [MOD 2] by decide).pow (t+1)
  have he : m + 3 ^ (t+1) ≡ m [MOD 3 ^ t] := by
    rw [pow_succ, Nat.add_modulus_mul_modEq_iff]
  rw [← fullW_modEq t he]
  unfold Nat.ModEq at h3 h2
  apply fullW_pos
  refine ⟨by positivity, ?_, ?_⟩
  · rw [Nat.add_mod, h2]
    omega
  · simpa only [Nat.add_mod m _ 3, h3, Nat.zero_mod, add_zero, Nat.mod_mod] using hm

/-- A finite trace test using all inverse exponents and the exact
minimum over the prescribed depth and target ranges. -/
noncomputable def periodicTest (M : ℕ) : Test M :=
  testOfDominates M ((3*M+1).log2 + 4) le_rfl fullW fullW_zero
    (fullW_dominates _)

@[simp] theorem periodicTest_W (M : ℕ) : (periodicTest M).W = fullW := rfl

@[simp] theorem periodicTest_c (M : ℕ) :
    (periodicTest M).c = finiteFloor M fullW := rfl

theorem periodicPass (M : ℕ)
    (h : fullW M M ^ 2 ≤ (M : ℝ) * finiteFloor M fullW ^ 2) : Pass M :=
  ⟨periodicTest M, h⟩

end Collatz.Trace
