import Collatz.PhaseJoin
import Collatz.PhaseEnergy

/-! # The probability of meeting at unequal observation times

Pairs reaching a common component representative give a lower bound.
Pairs in distinct components bound the complementary probability.
-/

namespace Collatz.Phase

open Finset Filter Function Topology Mean Branch
open scoped Classical

noncomputable def asyncMeetings (k N : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 N ×ˢ Icc 1 N).filter fun z => Meet k z.1 z.2

noncomputable def asyncMeetingRate (N : ℕ) : ℝ :=
  ((asyncMeetings (20*Clock.bits N) N).card : ℝ)/(N:ℝ)^2

theorem through_common {k x y m : ℕ} (hx : Meet k x m) (hy : Meet k y m) :
    Meet (2*k) x y := by
  obtain ⟨i,hi,j,hj,he⟩ := hx
  obtain ⟨u,hu,v,hv,hf⟩ := hy
  exact ⟨v+i,by omega,j+u,by omega,by rw [iterate_add_apply,iterate_add_apply,he,hf,
    ← iterate_add_apply,← iterate_add_apply,Nat.add_comm v]⟩

theorem rectangles (N : ℕ) (s : Finset ℕ) (A B : ℕ → ℕ → Prop)
    (ha : ∀ m n, A m n → Component m n) (R : Finset (ℕ × ℕ))
    (hr : ∀ m x y, x ∈ Icc 1 N → y ∈ Icc 1 N → A m x → B m y → (x,y) ∈ R) :
    ∑ m ∈ s, ((count (A m) N : ℝ)/N)*((count (B m) N : ℝ)/N) ≤ (R.card:ℝ)/N^2 := by
  let F := fun m => anchors (A m) N ×ˢ anchors (B m) N
  have hd : Set.PairwiseDisjoint (s : Set ℕ) F := by
    intro i _ j _ h
    apply disjoint_left.mpr
    intro p hi hj
    have hi' := ha _ _ (mem_anchors.mp (mem_product.mp hi).1).2.2
    have hj' := ha _ _ (mem_anchors.mp (mem_product.mp hj).1).2.2
    exact h (Eq.trans (Eq.symm hi') hj')
  have hs : s.biUnion F ⊆ R := by
    rintro ⟨x,y⟩ h
    obtain ⟨m,_,hm⟩ := mem_biUnion.mp h
    obtain ⟨hx,hy⟩ := mem_product.mp hm
    obtain ⟨xl,xu,xa⟩ := mem_anchors.mp hx
    obtain ⟨yl,yu,yb⟩ := mem_anchors.mp hy
    exact hr m x y (mem_Icc.mpr ⟨xl,xu⟩) (mem_Icc.mpr ⟨yl,yu⟩) xa yb
  have hb := card_le_card hs
  rw [card_biUnion hd] at hb
  simp only [div_mul_div_comm,← sum_div, pow_two]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simp only [F,card_product] at hb
  unfold count
  exact_mod_cast hb

def prepared (m N n : ℕ) : Prop :=
  Component m n ∧ Meet (10*Clock.bits N) n m

theorem async_meeting_lower (N : ℕ) (s : Finset ℕ) :
    ∑ m ∈ s, ((count (prepared m N) N : ℝ)/N)^2 ≤ asyncMeetingRate N := by
  simp only [pow_two]
  unfold asyncMeetingRate
  apply rectangles N s (fun m => prepared m N) (fun m => prepared m N) (fun _ _ h => h.1)
  intro m x y hx hy ha hb
  exact mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,by
    rw [show 20*Clock.bits N = 2*(10*Clock.bits N) by omega]
    exact through_common ha.2 hb.2⟩

theorem async_meeting_compl (N : ℕ) (s : Finset ℕ) :
    ∑ m ∈ s, ((count (Component m) N : ℝ)/N)*
      ((count (fun n => ¬ Component m n) N : ℝ)/N) ≤ 1 - asyncMeetingRate N := by
  let D := Icc 1 N ×ˢ Icc 1 N
  let k := 20*Clock.bits N
  let R := D.filter fun z => ¬ Meet k z.1 z.2
  have h := rectangles N s Component (fun m n => ¬ Component m n) (fun _ _ h => h) R
    (fun m x y hx hy ha hb => mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,by
      rintro ⟨i,_,j,_,he⟩
      exact hb (Eq.trans (join_iff.mp ⟨j,i,he.symm⟩) ha)⟩)
  apply h.trans
  rw [le_sub_iff_add_le,asyncMeetingRate,← add_div]
  apply div_le_one_of_le₀ _ (by positivity)
  have he : R.card + (asyncMeetings k N).card = N^2 := by
    rw [Nat.add_comm,show asyncMeetings k N = D.filter (fun z => Meet k z.1 z.2) from rfl]
    unfold R
    rw [card_filter_add_card_filter_not]
    simp [D,pow_two]
  exact_mod_cast he.le

theorem component_squares {a : ℕ → ℝ} (hd : ∀ m, HasDensity (Component m) (a m))
    (hs : HasSum a 1) : Summable (fun m => a m ^ 2) := by
  apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ hs.summable
  intro m
  have hl : 0 ≤ a m := ge_of_tendsto' (hd m) (fun _ => by positivity)
  have hu : 0 ≤ 1 - a m := ge_of_tendsto' (hd m).compl (fun _ => by positivity)
  rw [pow_two]
  exact mul_le_of_le_one_right hl (sub_nonneg.mp hu)

theorem async_meeting_limit {a : ℕ → ℝ} (hd : ∀ m, HasDensity (Component m) (a m))
    (hs : HasSum a 1) : Tendsto asyncMeetingRate atTop (𝓝 (∑' m, a m ^ 2)) := by
  have ha := (component_squares hd hs).hasSum
  have hp (m : ℕ) :
      Tendsto (fun N => (count (prepared m N) N : ℝ)/N) atTop (𝓝 (a m)) := by
    apply Bias.Rare.agree _ (hd m)
    apply (joined_early m).sub
    filter_upwards with N n _ _ h
    unfold prepared at h
    tauto
  apply tendsto_order.mpr
  constructor
  · intro x hx
    obtain ⟨s,h⟩ := (ha.eventually (lt_mem_nhds hx)).exists
    have hl := tendsto_finsetSum s (fun m _ => (hp m).pow 2)
    filter_upwards [hl.eventually (lt_mem_nhds h)] with N hN
    exact lt_of_lt_of_le hN (async_meeting_lower N s)
  · intro x hx
    have hc : HasSum (fun m => a m * (1-a m)) (1 - ∑' m, a m ^ 2) :=
      (hs.sub ha).congr_fun (fun m => by simp [pow_two,mul_sub])
    obtain ⟨s,h⟩ := (hc.eventually (lt_mem_nhds (sub_lt_sub_left hx 1))).exists
    have hl := tendsto_finsetSum s (fun m _ => (hd m).mul (hd m).compl)
    filter_upwards [hl.eventually (lt_mem_nhds h)] with N hN
    exact (sub_lt_sub_iff_left 1).mp (lt_of_lt_of_le hN (async_meeting_compl N s))

end Collatz.Phase
