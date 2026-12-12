import Collatz.PhaseRepeat
import Collatz.PhaseAsyncTail
import Collatz.PhaseSubmass

/-!
# Detecting escape by a finite pair event

Require the ordinary orbits to meet, allowing unequal times.
Exclude starts whose first shortcut orbit has already repeated.
The limit is the sum of squared masses of escaping components.
-/

namespace Collatz.Phase

open Finset Filter Function Topology Mean Branch Clock
open scoped Classical

noncomputable def flightRate (N : ℕ) : ℝ :=
  (((asyncMeetings (20*bits N) N).filter (fun z => ¬ Repeated (5*bits N) z.1)).card : ℝ) /
    (N:ℝ)^2

private theorem flight_compare (f : ℕ → Prop) (hf : ∀ m, f m ↔ ¬ Ends m) (N : ℕ) :
    asyncTail f N ≤ flightRate N ∧
    flightRate N ≤ asyncTail f N +
      (count (fun n => Ends n ∧ ¬ Repeated (5*bits N) n) N : ℝ)/N := by
  let S := asyncMeetings (20*bits N) N
  let T := S.filter (fun z => f (least z.1))
  let U := S.filter (fun z => ¬ Repeated (5*bits N) z.1)
  let E := fun n => Ends n ∧ ¬ Repeated (5*bits N) n
  have hl : T ⊆ U := by
    intro z hz
    obtain ⟨h,h'⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨h,fun hr => (hf _).mp h' ((ends_least _).mp (repeated_ends hr))⟩
  have hu : U ⊆ T ∪ (anchors E N ×ˢ Icc 1 N) := by
    intro z hz
    obtain ⟨h,h'⟩ := mem_filter.mp hz
    by_cases hc : Ends (least z.1)
    · obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp h).1
      exact mem_union_right _ (mem_product.mpr
        ⟨mem_anchors.mpr ⟨(mem_Icc.mp hx).1,(mem_Icc.mp hx).2,(ends_least _).mpr hc,h'⟩,hy⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨h,(hf _).mpr hc⟩)
  have hc := (card_le_card hu).trans (card_union_le _ _)
  rw [card_product,Nat.card_Icc,Nat.add_sub_cancel] at hc
  refine ⟨div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card hl)) (sq_nonneg _),?_⟩
  change (U.card:ℝ)/N^2 ≤ (T.card:ℝ)/N^2 + (count E N:ℝ)/N
  calc
    _ ≤ ((T.card:ℝ)+(count E N:ℝ)*N)/N^2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      unfold count
      exact_mod_cast hc
    _ = _ := by
      by_cases hn : N = 0
      · subst N; simp
      field_simp

noncomputable def flightWeights (a : ℕ → ℝ) (m : ℕ) : ℝ :=
  if Ends m then 0 else a m

variable {a : ℕ → ℝ}

theorem flight_limit (hd : ∀ m, HasDensity (Component m) (a m)) (hs : HasSum a 1) :
    Tendsto flightRate atTop (𝓝 (∑' m, flightWeights a m ^ 2)) := by
  let f := fun m => ¬ Ends m
  have ht := async_tail_limit f hd hs
  rw [show (∑' m, @ite ℝ (f m) (Classical.propDecidable _) (a m ^ 2) 0) = ∑' m, flightWeights a m ^ 2 from
    tsum_congr (fun m => by by_cases h : Ends m <;> simp [f,flightWeights,h])] at ht
  have hu := ht.add early_repeat
  rw [add_zero] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht hu
    (fun N => (flight_compare f (fun _ => Iff.rfl) N).1) (fun N => (flight_compare f (fun _ => Iff.rfl) N).2)

theorem flight_sum (hd : ∀ m, HasDensity (Component m) (a m)) :
    HasSum (flightWeights a) (1-totalMass) := by
  let P := fun m n : ℕ => Component m n ∧ ¬ Ends m
  have hp (m : ℕ) : HasDensity (P m) (flightWeights a m) := by
    by_cases he : Ends m
    · simp [P,he,HasDensity,flightWeights,count,anchors]
    simpa [P,he,flightWeights] using hd m
  obtain ⟨u,hu,hs⟩ := Branch.countable (P := P) (B := 0)
    (fun m n _ => by simp only [P,Component,least_shortcut])
    (fun _ _ _ h h' => Eq.trans (Eq.symm h.1) h'.1) hp
  have h : (fun n => ∃ m, P m n) = (fun n => ¬ Ends n) := by
    ext n
    simp [P,Component,← ends_least n]
  rw [h] at hu
  rw [← tendsto_nhds_unique hu escape_density]
  exact hs

theorem flight_compressed (r : ℝ) (hr : 9659067/10000000 < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ R ≥ 8, ∀ {D : ℝ}, Tendsto flightRate atTop (𝓝 D) →
      0 ≤ D ∧ Real.sqrt D ≤ 1-totalMass ∧
      1-totalMass ≤ K*r^R + Real.sqrt (classBound R*D) := by
  obtain ⟨K,hK,hb⟩ := submass_compressed r hr
  refine ⟨K,hK,?_⟩
  intro R hR D ht
  obtain ⟨a,hs,_,hd,_⟩ := component_law
  obtain rfl := tendsto_nhds_unique ht (flight_limit hd hs)
  have hl (m : ℕ) : 0 ≤ flightWeights a m := by
    unfold flightWeights
    split <;> first | exact le_rfl | exact component_nonneg hd m
  have hu (m : ℕ) : flightWeights a m ≤ a m := by
    unfold flightWeights
    split <;> first | exact le_rfl | exact component_nonneg hd m
  exact ⟨tsum_nonneg (fun _ => sq_nonneg _),
    Real.sqrt_le_iff.mpr ⟨sub_nonneg.mpr total_le_one,squares_le_mass hl (flight_sum hd)⟩,
    hb R hR hd hs hl hu (flight_sum hd)⟩

theorem flight_bounds (r : ℝ) (hr : 9659067/10000000 < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ R ≥ 8, ∀ {D : ℝ}, Tendsto flightRate atTop (𝓝 D) →
      0 ≤ D ∧ Real.sqrt D ≤ 1-totalMass ∧
      1-totalMass ≤ K*r^R + Real.sqrt ((2:ℝ)^R*D) := by
  obtain ⟨K,hK,hb⟩ := flight_compressed r hr
  refine ⟨K,hK,?_⟩
  intro R hR D ht
  obtain ⟨h₁,h₂,h₃⟩ := hb R hR ht
  refine ⟨h₁,h₂,h₃.trans (add_le_add le_rfl (Real.sqrt_le_sqrt ?_))⟩
  exact mul_le_mul_of_nonneg_right (min_le_left _ _) h₁

theorem flight_iff :
    Tendsto flightRate atTop (𝓝 0) ↔ ∀ n : ℕ, 0 < n → Ends n := by
  obtain ⟨a,hs,_,hd,_⟩ := component_law
  have hl (m : ℕ) : 0 ≤ flightWeights a m := by
    unfold flightWeights
    split <;> first | exact le_rfl | exact component_nonneg hd m
  have ht := flight_limit hd hs
  rw [← no_escape_iff,eq_comm (a := totalMass),← sub_eq_zero,
      ← submass_zero hl (flight_sum hd)]
  exact ⟨fun h => tendsto_nhds_unique ht h,fun h => h ▸ ht⟩

end Collatz.Phase
