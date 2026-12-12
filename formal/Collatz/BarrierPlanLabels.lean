import Collatz.BarrierPlanMass

/-!
# Compression of terminal labels and component representatives

When a label can change, its index is bounded by the size of the
state reached. Passing from rank q to q−1 therefore creates only O(q)
such labels in addition to those of the short barrier exceptions.
-/

namespace Collatz.Barrier

open Finset Collatz.Branch
open scoped Classical

/-- A label that can be lost by time t is already small at that scale. -/
def Persistent (f : ℕ → ℕ) : Prop :=
  ∀ n t : ℕ, 0 < n → f (shortcut^[t] n) = f n ∨ 2^(f n) ≤ 2^t*n

theorem least_persistent : Persistent least := by
  intro n t _
  left
  induction t with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply',least_shortcut,ih]

private theorem root_large (j : ℕ) : 2^j ≤ root j := by
  induction j with
  | zero => decide
  | succ j ih => rw [pow_succ,root]; omega

private theorem grow (n t : ℕ) : shortcut^[t] n ≤ 2^t*n := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h (m : ℕ) : shortcut m ≤ 2*m := by unfold shortcut; split <;> omega
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
    exact (h _).trans (Nat.mul_le_mul_left _ ih)

theorem tag_persistent : Persistent tag := by
  intro n t hn
  by_cases he : ∃ j, Member j n
  · obtain ⟨j,hj⟩ := he
    rw [tag_eq hj]
    obtain ⟨i,hi⟩ := hj
    rcases le_total t i with h | h
    · left
      obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le' h
      rw [hk,Function.iterate_add_apply] at hi
      exact tag_eq ⟨k,hi⟩
    right
    exact (root_large j).trans (hi ▸
      ((grow n i).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h))))
  · right
    rw [tag,dite_eq_right he,pow_zero]
    exact hn.trans_le (Nat.le_mul_of_pos_left n (Nat.two_pow_pos t))

namespace Plan

variable (P : Scheme)

private theorem image_step {f : ℕ → ℕ} (hf : Persistent f) {q : ℕ} (hq : 10000000 ≤ q) :
    (Icc 1 (2^q)).image f ⊆ (Icc 1 (2^(q-1))).image f ∪
      ((blocked P q).image f ∪ range (3*q+1)) := by
  obtain ⟨hd,_,ht⟩ := P.room q hq
  intro a ha
  obtain ⟨n,hn,rfl⟩ := mem_image.mp ha
  obtain ⟨hl,hu⟩ := mem_Icc.mp hn
  by_cases hb : n ∈ blocked P q
  · exact mem_union_right _ (mem_union_left _ (mem_image.mpr ⟨n,hb,rfl⟩))
  have hc : ∃ t ≤ P.duration q, shortcut^[t] n ≤ 2^(q-P.drop q) := by
    by_contra! h
    exact hb (mem_filter.mpr ⟨mem_Icc.mpr ⟨hl,hu⟩,h⟩)
  obtain ⟨t,ht,he⟩ := hc
  rcases hf n t hl with hm | hm
  · have hp : 0 < shortcut^[t] n := by
      clear ht he hm
      induction t with
      | zero => exact hl
      | succ t ih => rw [Function.iterate_succ_apply'];exact shortcut_pos ih
    have hb' := he.trans (Nat.pow_le_pow_right (by decide) (by omega : q-P.drop q ≤ q-1))
    exact mem_union_left _ (mem_image.mpr ⟨_,mem_Icc.mpr ⟨hp,hb'⟩,hm⟩)
  · have hb' := hm.trans (Nat.mul_le_mul_left _ hu)
    rw [← pow_add] at hb'
    have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp hb'
    exact mem_union_right _ (mem_union_right _ (mem_range.mpr (by omega)))

/-- The schedule used for a single drop may depend on the rank.
The proof of the label bound needs no control of later drops. -/
def OneRate : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ q ≥ 10000001, ∃ S : Scheme,
    ((blocked S q).card : ℝ) ≤ K * 2^q * P.localBase^q

theorem one_of_rate (h : Rate P) : OneRate P := by
  obtain ⟨K,hK,hb⟩ := h
  exact ⟨K,hK,fun q _ => ⟨P,hb q⟩⟩

/-- A common constant bounds all such label images. -/
theorem labels_card_local (hsu : Suitable P) (h : OneRate P) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, ∀ f : ℕ → ℕ, Persistent f →
      (((Icc 1 (2^q)).image f).card:ℝ) ≤ C * (2*P.localBase:ℝ)^q := by
  have h₀ := P.local_pos
  have h₁ : 3/2 ≤ 2*P.localBase := by linarith [hsu.lower]
  obtain ⟨K,hK,hb⟩ := h
  let L : ℕ := 10000001
  let C : ℝ := 2^L + 3*(K+6)
  have hC : 0 < C := by unfold C;positivity
  have hD : 3*(K+6) ≤ C := le_add_of_nonneg_left (by positivity)
  have hCL : (2:ℝ)^L ≤ C := le_add_of_nonneg_right (by positivity)
  clear_value C
  refine ⟨C,hC,?_⟩
  intro q f hf
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases hq : q < L
    · have ht : ((Icc 1 (2^q)).image f).card ≤ 2^q := card_image_le.trans (by simp)
      apply (Nat.cast_le (α := ℝ) |>.mpr ht).trans
      push_cast
      apply (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hq.le).trans
      apply le_trans hCL
      exact le_mul_of_one_le_right hC.le (one_le_pow₀ (by linarith))
    have hq' : 10000001 ≤ q := le_of_not_gt hq
    obtain ⟨S,hm⟩ := hb q hq'
    have ht := (card_le_card (image_step S hf (by omega : 10000000 ≤ q))).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left ((card_union_le _ _).trans
        (Nat.add_le_add_right card_image_le _)) _))
    rw [card_range] at ht
    apply (Nat.cast_le (α := ℝ) |>.mpr ht).trans
    push_cast
    rw [mul_assoc, ← mul_pow] at hm
    have hn : (3*q+1:ℝ) ≤ 6*(2*P.localBase:ℝ)^q := by linarith only [linear_bound h₁ q (by omega)]
    apply (add_le_add (ih (q-1) (by omega)) (add_le_add hm hn)).trans
    rw [show (2*P.localBase:ℝ)^q = (2*P.localBase:ℝ)^(q-1) *
      (2*P.localBase) by rw [←pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ q)]]
    have hp : 0 < (2*P.localBase:ℝ)^(q-1) := by positivity
    linarith only [mul_le_mul_of_nonneg_right hD (mul_pos hp (by positivity : 0 < 2*P.localBase)).le,
      mul_le_mul_of_nonneg_left h₁ (mul_pos hC hp).le]

theorem tags_card_local (hsu : Suitable P) (h : OneRate P) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ,
      ((tags (2^q)).card:ℝ) ≤ C * (2*P.localBase:ℝ)^q := by
  obtain ⟨C,hC,hh⟩ := labels_card_local P hsu h
  exact ⟨C,hC,fun q => hh q tag tag_persistent⟩

theorem labels_card (hsu : Suitable P) (h : Rate P) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, ∀ f : ℕ → ℕ, Persistent f →
      (((Icc 1 (2^q)).image f).card:ℝ) ≤ C * (2*P.localBase:ℝ)^q :=
  labels_card_local P hsu (one_of_rate P h)

theorem tags_card (hsu : Suitable P) (h : Rate P) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ,
      ((tags (2^q)).card:ℝ) ≤ C * (2*P.localBase:ℝ)^q :=
  tags_card_local P hsu (one_of_rate P h)

end Plan

end Collatz.Barrier
