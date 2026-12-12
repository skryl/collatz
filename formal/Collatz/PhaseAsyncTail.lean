import Collatz.PhaseMeet

/-! # Splitting the meeting probability by component labels -/

namespace Collatz.Phase

open Finset Filter Function Topology Mean Branch
open scoped Classical

noncomputable def asyncTail (f : ℕ → Prop) (N : ℕ) : ℝ :=
  (((asyncMeetings (20*Clock.bits N) N).filter (fun z => f (Branch.least z.1))).card : ℝ) /
    (N:ℝ)^2

theorem async_tail_lower (f : ℕ → Prop) (N : ℕ) (s : Finset ℕ) :
    ∑ m ∈ s, (if f m then ((count (prepared m N) N : ℝ)/N)^2 else 0) ≤ asyncTail f N := by
  let A := fun m n => prepared m N n ∧ f m
  have hr := rectangles N s A A (fun _ _ h => h.1.1)
    ((asyncMeetings (20*Clock.bits N) N).filter (fun z => f (Branch.least z.1))) (by
      intro m x y hx hy ha hb
      apply mem_filter.mpr
      refine ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,?_⟩,?_⟩
      · rw [show 20*Clock.bits N = 2*(10*Clock.bits N) by omega]
        exact through_common ha.1.2 hb.1.2
      · exact (ha.1.1 : least x = m).symm ▸ ha.2)
  refine le_trans (le_of_eq ?_) hr
  apply sum_congr rfl
  intro m _
  by_cases h : f m
  · simp [h,A,pow_two]
  · simp [h,A,count,anchors]

variable {a : ℕ → ℝ}

private theorem tail_summable (f : ℕ → Prop)
    (hd : ∀ m, HasDensity (Component m) (a m)) (hs : HasSum a 1) :
    Summable (fun m => if f m then a m ^ 2 else 0) := by
  apply Summable.of_nonneg_of_le _ _ (component_squares hd hs)
  · intro m; split <;> positivity
  · intro m; split <;> simp [sq_nonneg]

private theorem tail_gt (f : ℕ → Prop)
    (hd : ∀ m, HasDensity (Component m) (a m)) (hs : HasSum a 1) (x : ℝ)
    (hx : x < ∑' m, if f m then a m ^ 2 else 0) :
    ∀ᶠ N in atTop, x < asyncTail f N := by
  have hp (m : ℕ) :
      Tendsto (fun N => if f m then ((count (prepared m N) N : ℝ)/N)^2 else 0)
        atTop (𝓝 (if f m then a m ^ 2 else 0)) := by
    by_cases h : f m
    · simp only [ite_eq_left h]
      apply Tendsto.pow
      apply Bias.Rare.agree _ (hd m)
      apply (joined_early m).sub
      filter_upwards with N n _ _ h
      unfold prepared at h
      tauto
    · simp [h]
  obtain ⟨s,h⟩ := ((tail_summable f hd hs).hasSum.eventually (lt_mem_nhds hx)).exists
  have hl := tendsto_finsetSum s (fun m _ => hp m)
  filter_upwards [hl.eventually (lt_mem_nhds h)] with N hN
  exact lt_of_lt_of_le hN (async_tail_lower f N s)

theorem async_tail_limit (f : ℕ → Prop)
    (hd : ∀ m, HasDensity (Component m) (a m)) (hs : HasSum a 1) :
    Tendsto (asyncTail f) atTop (𝓝 (∑' m, if f m then a m ^ 2 else 0)) := by
  let g := fun m => ¬ f m
  have he := (tail_summable f hd hs).tsum_add (tail_summable g hd hs)
  have ht : (∑' m, ((if f m then a m ^ 2 else 0) +
      @ite ℝ (g m) (Classical.propDecidable _) (a m ^ 2) 0)) = ∑' m, a m ^ 2 :=
    tsum_congr fun m => by by_cases h : f m <;> simp [g,h]
  have hsum := he.symm.trans ht
  refine tendsto_order.mpr ⟨tail_gt f hd hs,?_⟩
  intro x hx
  obtain ⟨b,hb,hb'⟩ := exists_between hx
  have hq := tail_gt g hd hs ((∑' m, a m^2) - b) (by linarith only [hsum,hb])
  have hu := (async_meeting_limit hd hs).eventually_lt_const
    (show (∑' m, a m^2) < (∑' m, a m^2)+x-b by linarith only [hb'])
  filter_upwards [hq,hu] with N hn hN
  have he' : asyncTail f N + asyncTail g N = asyncMeetingRate N := by
    unfold asyncTail asyncMeetingRate g
    rw [← add_div, ← Nat.cast_add, card_filter_add_card_filter_not]
  linarith only [he',hn,hN]

end Collatz.Phase
