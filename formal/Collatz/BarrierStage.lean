import Collatz.BarrierShapeCount
import Collatz.BarrierAtypical

/-!
# Counting all blocked starts on a complete binary period
-/

namespace Collatz.Barrier

open Finset Function
open scoped Classical

/-- The shape register has only six coordinates growing with the sample rank.
Bounds for one shape are uniform over its other two rounding parameters. -/
theorem regular_card {k m : ℕ} (hm : 100 ≤ m) (hk : 20000*m ≤ k)
    (hk' : k < 20000*(m+1)) (S : Finset ℕ)
    (hs : ∀ n ∈ S, n ∈ blocked k ∧ Regular k m n) :
    (S.card:ℝ) ≤ 30 * ((k:ℝ)+1)^6 * (2^k * (9658893/10000000:ℝ)^k) := by
  let fiber := fun a : Shape => S.filter fun n => a.Usable k m n
  have hsub : S ⊆ (shapes k).biUnion fiber := by
    intro n hn
    obtain ⟨a,ha,h⟩ := Shape.usable_exists hm hk hk' (hs n hn).1 (hs n hn).2
    exact mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨hn,h⟩⟩
  calc
    _ ≤ ∑ a ∈ shapes k, ((fiber a).card : ℝ) := by
      exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _a ∈ shapes k, 2^k * (9658893/10000000:ℝ)^k :=
      sum_le_sum fun a _ => Shape.card_one (a := a) hm hk hk' (fiber a)
        (fun _ hn => (mem_filter.mp hn).2)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast shapes_card k

private theorem small (k : ℕ) (hk : k ≤ 2000000) :
    ((blocked k).card:ℝ) ≤ (2:ℝ)^2000000 * 2^k * (9658895/10000000:ℝ)^k := by
  have h : (blocked k).card ≤ (2:ℕ)^k := by
    apply (card_filter_le _ _).trans
    simp
  apply (Nat.cast_le (α := ℝ) |>.mpr h).trans
  rw [Nat.cast_pow, Nat.cast_ofNat]
  have he : (1/2:ℝ)^2000000 ≤ (9658895/10000000:ℝ)^k :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk).trans
      (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
  apply le_trans _ (mul_le_mul_of_nonneg_left he (by positivity))
  rw [mul_right_comm, ← mul_pow, show (2:ℝ)*(1/2) = 1 by norm_num, one_pow, one_mul]

/-- Short-scale descent beyond the binary entropy threshold, including all small ranks. -/
theorem stage : Rate := by
  obtain ⟨A,hA,ha⟩ := absorb (9658893/10000000) (9658895/10000000)
    (by norm_num) (by norm_num) 6
  obtain ⟨B,hB,hb⟩ := atypical
  refine ⟨2^2000000 + 30*A + B, by positivity, fun k => ?_⟩
  let m := k / 20000
  have hk : 20000*m ≤ k := by unfold m; omega
  have hk' : k < 20000*(m+1) := by unfold m; omega
  by_cases hm : 100 ≤ m
  · let S := (blocked k).filter (Regular k m)
    let T := (blocked k).filter fun n => ¬ Regular k m n
    have hs := regular_card hm hk hk' S (fun _ hn => mem_filter.mp hn)
    have ht := hb k m hk hk' T (by
      intro n hn
      obtain ⟨hv,hr⟩ := mem_filter.mp hn
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp (mem_filter.mp hv).1
      exact ⟨h₁,h₂,slope hm hk hk' hv k (by omega),hr⟩)
    have he : (blocked k).card = S.card + T.card :=
      (card_filter_add_card_filter_not (Regular k m)).symm
    rw [he, Nat.cast_add, add_mul, add_mul]
    exact add_le_add (hs.trans (by
      calc
        _ = 30 * 2^k * (((k:ℝ)+1)^6 * (9658893/10000000:ℝ)^k) := by ring
        _ ≤ 30 * 2^k * (A * (9658895/10000000:ℝ)^k) :=
          mul_le_mul_of_nonneg_left (ha k) (by positivity)
        _ ≤ _ := by
          rw [show 30 * (2:ℝ)^k * (A * (9658895/10000000)^k) =
            30 * A * 2^k * (9658895/10000000)^k by ring]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (le_add_of_nonneg_left (by positivity)) (by positivity)) (by positivity))) ht
  · refine (small k (by omega)).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_trans (le_add_of_nonneg_right (by positivity : 0 ≤ 30*A))
        (le_add_of_nonneg_right hB.le)) (by positivity)) (by positivity)

end Collatz.Barrier
