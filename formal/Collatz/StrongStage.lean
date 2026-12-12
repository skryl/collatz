import Collatz.StrongAtypical
import Collatz.StrongShapeCount

/-!
# Counting all high-slope starts uniformly in the translate
-/

namespace Collatz.Barrier.Strong

open Finset Function
open scoped Classical

/-- Only one additional unbounded coordinate per record is needed to
split the excess. Rounding costs a bounded number of values at every translate. -/
theorem regular_card {k m lo : ℕ} (hm : 1000 ≤ m) (hk : 14000*m ≤ k)
    (hk' : k < 14000*(m+1)) (S : Finset ℕ)
    (hs : ∀ n ∈ S, (lo ≤ n ∧ n < lo+2^k) ∧ Tall k m n ∧ Regular k m n) :
    (S.card:ℝ) ≤ 60 * ((k:ℝ)+1)^7 * (2^k * (965725/1000000:ℝ)^k) := by
  let fiber := fun w : Shape × ℕ × ℕ => S.filter fun n =>
    Admissible w.1 w.2.1 w.2.2 k m n
  have hsub : S ⊆ (records k m lo).biUnion fiber := by
    intro n hn
    obtain ⟨hr,ht,h⟩ := hs n hn
    obtain ⟨w,hw,h⟩ := record_exists hm hk hr ht h
    exact mem_biUnion.mpr ⟨w,hw,mem_filter.mpr ⟨hn,h⟩⟩
  calc
    _ ≤ ∑ w ∈ records k m lo, ((fiber w).card : ℝ) := by
      exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _w ∈ records k m lo, 2^k * (965725/1000000:ℝ)^k :=
      sum_le_sum fun w _ => card_one (a := w.1) (H := w.2.1) (d := w.2.2) (lo := lo)
        hm hk hk' (fiber w) (fun n hn => (hs n (mem_filter.mp hn).1).1)
          (fun _ hn => (mem_filter.mp hn).2)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast records_card (lo := lo) hk

private theorem small (k m lo : ℕ) (hk : k ≤ 14000000) :
    (((Ico lo (lo+2^k)).filter (Tall k m)).card:ℝ) ≤ (2:ℝ)^14000000 * 2^k * (9657251/10000000:ℝ)^k := by
  have h : ((Ico lo (lo+2^k)).filter (Tall k m)).card ≤ (2:ℕ)^k := by
    apply (card_filter_le _ _).trans
    simp
  apply (Nat.cast_le (α := ℝ) |>.mpr h).trans
  rw [Nat.cast_pow, Nat.cast_ofNat]
  have he : (1/2:ℝ)^14000000 ≤ (9657251/10000000:ℝ)^k :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk).trans
      (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
  apply le_trans _ (mul_le_mul_of_nonneg_left he (by positivity))
  rw [mul_right_comm, ← mul_pow, show (2:ℝ)*(1/2) = 1 by norm_num, one_pow, one_mul]

/-- A slope estimate beyond the entropy threshold on every translated period. -/
theorem uniform : UniformRate := by
  obtain ⟨A,hA,ha⟩ := absorb (965725/1000000) (9657251/10000000)
    (by norm_num) (by norm_num) 7
  obtain ⟨B,hB,hb⟩ := atypical
  refine ⟨2^14000000 + 60*A + B, by positivity, ?_⟩
  intro k m lo hk hk'
  by_cases hm : 1000 ≤ m
  · let F := (Ico lo (lo+2^k)).filter (Tall k m)
    let S := F.filter (Regular k m)
    let T := F.filter fun n => ¬ Regular k m n
    have hs := regular_card (lo := lo) hm hk hk' S (by
      intro n hn
      obtain ⟨hf,hr⟩ := mem_filter.mp hn
      obtain ⟨hv,ht⟩ := mem_filter.mp hf
      exact ⟨mem_Ico.mp hv,ht,hr⟩)
    have ht := hb k m hk hk' lo T (by
      intro n hn
      obtain ⟨hf,hr⟩ := mem_filter.mp hn
      obtain ⟨hv,ht⟩ := mem_filter.mp hf
      exact ⟨(mem_Ico.mp hv).1,(mem_Ico.mp hv).2,ht k (by omega),hr⟩)
    have he : F.card = S.card + T.card :=
      (card_filter_add_card_filter_not (Regular k m)).symm
    rw [he, Nat.cast_add, add_mul, add_mul]
    exact add_le_add (hs.trans (by
      calc
        _ = 60 * 2^k * (((k:ℝ)+1)^7 * (965725/1000000:ℝ)^k) := by ring
        _ ≤ 60 * 2^k * (A * (9657251/10000000:ℝ)^k) :=
          mul_le_mul_of_nonneg_left (ha k) (by positivity)
        _ ≤ _ := by
          rw [show 60 * (2:ℝ)^k * (A * (9657251/10000000)^k) =
            60 * A * 2^k * (9657251/10000000)^k by ring]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (le_add_of_nonneg_left (by positivity)) (by positivity)) (by positivity))) ht
  · refine (small k m lo (by omega)).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_trans (le_add_of_nonneg_right (by positivity : 0 ≤ 60*A))
        (le_add_of_nonneg_right hB.le)) (by positivity)) (by positivity)

/-- Specialize to a period beginning at one. The short initial range
is again paid for by a fixed constant. -/
theorem stage : Rate := by
  obtain ⟨K,hK,h⟩ := uniform
  refine ⟨K + 2^14000000, by positivity, fun k => ?_⟩
  let m := k / 14000
  have hk : 14000*m ≤ k := by unfold m; omega
  have hk' : k < 14000*(m+1) := by unfold m; omega
  by_cases hm : 1000 ≤ m
  · have hs : blocked k ⊆ (Ico 1 (1+2^k)).filter (Tall k m) := by
      intro n hn
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp (mem_filter.mp hn).1
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨h₁, by omega⟩,tall_of_blocked hm hk hk' hn⟩
    apply ((Nat.cast_le (α := ℝ)).mpr (card_le_card hs)).trans
    apply (h k m 1 hk hk').trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (by positivity)) (by positivity)
  have h₀ : (blocked k).card ≤ (2:ℕ)^k := (card_filter_le _ _).trans (by simp)
  apply ((Nat.cast_le (α := ℝ)).mpr h₀).trans
  rw [Nat.cast_pow,Nat.cast_ofNat]
  have hl : (1/2:ℝ)^14000000 ≤ (9657251/10000000:ℝ)^k :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : k ≤ 14000000)).trans
      (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
  apply le_trans _ (mul_le_mul_of_nonneg_left hl (by positivity))
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK.le) (by positivity)) (by positivity))
  rw [mul_right_comm, ← mul_pow, show (2:ℝ)*(1/2)=1 by norm_num, one_pow, one_mul]

end Collatz.Barrier.Strong
