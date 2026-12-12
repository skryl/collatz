import Collatz.BarrierPlanLabels
import Collatz.PhaseSubmass

/-!
# Bounds uniform in any family of branches or components

Only labels occupied below the cutoff are used in Cauchy–Schwarz.
The tail and the number of those labels both use the short estimate.
-/

namespace Collatz.Barrier.Plan

open Finset Filter Collatz.Mean Collatz.Branch
open scoped Classical

variable (P : Scheme)

private theorem dominated {S : Finset ℕ} {a p : ℕ → ℝ} {u v E B : ℝ}
    (ha : HasSum a v) (ht : v - ∑ i ∈ S, a i ≤ E)
    (hl : ∀ i, 0 ≤ p i) (hu : ∀ i, p i ≤ a i) (hp : HasSum p u)
    (hc : (((S.filter fun i => 0 < p i).card:ℕ):ℝ) ≤ B) :
    u ≤ E + Real.sqrt (B * ∑' i, p i ^ 2) := by
  have hs := ha.sub hp
  have hh := hs.summable.sum_le_tsum S (fun i _ => sub_nonneg.mpr (hu i))
  rw [sum_sub_distrib, hs.tsum_eq] at hh
  have hf : u ≤ E + ∑ i ∈ S, p i := by linarith only [hh,ht]
  refine hf.trans (add_le_add le_rfl (Real.le_sqrt_of_sq_le ?_))
  let F := S.filter fun i => 0 < p i
  have heq : ∑ i ∈ F, p i = ∑ i ∈ S, p i := by
    apply sum_subset (filter_subset _ _)
    intro i hi hf
    exact (hl i).eq_or_lt.resolve_right (fun h => hf (mem_filter.mpr ⟨hi,h⟩)) |>.symm
  rw [← heq]
  refine (sq_sum_le_card_mul_sum_sq (s := F) (f := p)).trans ?_
  have hq : Summable (fun m => p m ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) ?_ (hp.mul_right u).summable
    intro i
    have hx := hp.summable.sum_le_tsum {i} (fun j _ => hl j)
    rw [sum_singleton,hp.tsum_eq] at hx
    rw [sq]
    exact mul_le_mul_of_nonneg_left hx (hl i)
  exact mul_le_mul hc (hq.sum_le_tsum _ (fun _ _ => sq_nonneg _))
    (by positivity) ((Nat.cast_nonneg _).trans hc)

theorem terminal_compressed (hsu : Suitable P) (h : Rate P) (r : ℝ) (hr : P.localBase < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ R ≥ 8, ∀ {a p : ℕ → ℝ} {u v : ℝ},
      (∀ j, HasDensity (Member j) (a j)) → HasDensity Reaches v →
      (∀ j, 0 ≤ p j) → (∀ j, p j ≤ a j) → HasSum p u →
      u ≤ K*r^R + Real.sqrt (K*(2*P.localBase:ℝ)^R * ∑' j, p j ^ 2) := by
  obtain ⟨D,hD,hc⟩ := tags_card P hsu h
  obtain ⟨K,hK,ht⟩ := mass_tail P hsu h r hr
  have hp' := P.local_pos
  have hr' : 0 < r := hp'.trans hr
  refine ⟨K+D,by positivity,?_⟩
  intro R hR a p u v hd hs hl hu hp
  refine dominated (S := tags (2^R)) (branch_sum hd hs) ?_ hl hu hp ?_
  · exact ((ht R hR a v hd hs).2).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD.le) (by positivity))
  · apply ((Nat.cast_le (α := ℝ) |>.mpr (card_filter_le _ _)).trans (hc R)).trans
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK.le) (by positivity)

theorem submass_compressed (hsu : Suitable P) (h : Rate P) (r : ℝ) (hr : P.localBase < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ R ≥ 8, ∀ {a p : ℕ → ℝ} {u : ℝ},
      (∀ m, HasDensity (Component m) (a m)) → HasSum a 1 →
      (∀ m, 0 ≤ p m) → (∀ m, p m ≤ a m) → HasSum p u →
      u ≤ K*r^R + Real.sqrt (K*(2*P.localBase:ℝ)^R * ∑' m, p m ^ 2) := by
  obtain ⟨D,hD,hc⟩ := labels_card P hsu h
  obtain ⟨K,hK,ht⟩ := component_tail P hsu h r hr
  have hp' := P.local_pos
  have hr' : 0 < r := hp'.trans hr
  refine ⟨K+D,by positivity,?_⟩
  intro R hR a p u hd hs hl hu hp
  refine dominated (S := range (2^R+1)) hs ?_ hl hu hp ?_
  · exact ((ht R hR a hd).2).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD.le) (by positivity))
  have hi : (range (2^R+1)).filter (fun m => 0 < p m) ⊆
      (Icc 1 (2^R)).image least := by
    obtain ⟨b,_,_,hb,hpos⟩ := component_law
    intro m hm
    obtain ⟨hm,hm'⟩ := mem_filter.mp hm
    have hb' : 0 < b m := by
      rw [← tendsto_nhds_unique (hd m) (hb m)]
      exact hm'.trans_le (hu m)
    obtain ⟨hlo,he⟩ := (hpos m).mp hb'
    exact mem_image.mpr ⟨m,mem_Icc.mpr ⟨hlo,Nat.le_of_lt_succ (mem_range.mp hm)⟩,he⟩
  apply ((Nat.cast_le (α := ℝ) |>.mpr (card_le_card hi)).trans (hc R least least_persistent)).trans
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK.le) (by positivity)

end Collatz.Barrier.Plan
