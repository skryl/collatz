import Collatz.FactorTightMass

/-!
# Compression by the labels of small states

Both lists of labels are determined by the rank before any weights are
chosen. We bound the discarded mass for every dominated sequence and
use only its squared weights on this list in the finite estimate.
-/

namespace Collatz.Barrier.Strong.Factor.Tight

open Finset Filter Topology Collatz.Mean Collatz.Branch
open scoped Classical

/-- The occupied representatives suffice, even for an arbitrary choice
of limiting densities. -/
theorem representatives_tail (r : ℝ) (hr : 964407/1000000 < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ R ≥ 8, ∀ a : ℕ → ℝ,
      (∀ m, HasDensity (Component m) (a m)) →
      1 - ∑ i ∈ (Icc 1 (2^R)).image least, a i ≤ K*r^R := by
  obtain ⟨K,hK,ht⟩ := component_tail r hr
  refine ⟨K,hK,?_⟩
  intro R hR a hd
  apply le_trans _ (ht R hR a hd).2
  apply sub_le_sub_left
  have h₀ : ∀ i, 0 ≤ a i := Phase.component_nonneg hd
  obtain ⟨b,_,_,hb,hpos⟩ := component_law
  have he : b = a := funext fun m => tendsto_nhds_unique (hb m) (hd m)
  subst b
  let F := (range (2^R+1)).filter fun i => 0 < a i
  have hs : ∑ i ∈ F, a i = ∑ i ∈ range (2^R+1), a i := by
    apply sum_subset (filter_subset _ _)
    intro i hi hf
    exact le_antisymm (not_lt.mp fun h => hf (mem_filter.mpr ⟨hi,h⟩)) (h₀ i)
  rw [← hs]
  apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => h₀ i)
  intro i hi
  obtain ⟨hi,hp⟩ := mem_filter.mp hi
  obtain ⟨hl,he⟩ := (hpos i).mp hp
  exact mem_image.mpr ⟨i,mem_Icc.mpr ⟨hl,Nat.le_of_lt_succ (mem_range.mp hi)⟩,he⟩

/-- Finite list control for any submass of a summable family. -/
theorem list_control {S : Finset ℕ} {a p : ℕ → ℝ} {u v E B : ℝ}
    (ha : HasSum a v) (ht : v - ∑ i ∈ S, a i ≤ E) (hc : (S.card:ℝ) ≤ B)
    (_hl : ∀ i, 0 ≤ p i) (hu : ∀ i, p i ≤ a i) (hp : HasSum p u) :
    u ≤ E + Real.sqrt (B * ∑ i ∈ S, p i ^ 2) := by
  have hs := ha.sub hp
  have hh := hs.summable.sum_le_tsum S (fun i _ => sub_nonneg.mpr (hu i))
  rw [sum_sub_distrib, hs.tsum_eq] at hh
  refine le_trans (show u ≤ E + ∑ i ∈ S, p i by linarith only [hh,ht]) ?_
  apply add_le_add le_rfl
  apply Real.le_sqrt_of_sq_le
  exact (sq_sum_le_card_mul_sum_sq (s := S) (f := p)).trans
    (mul_le_mul_of_nonneg_right hc (by positivity))

private theorem list_tsum {S : Finset ℕ} {a p : ℕ → ℝ} {u v r K D : ℝ} {R : ℕ}
    (ha : HasSum a v) (ht : v - ∑ i ∈ S, a i ≤ K*r^R)
    (hc : (S.card:ℝ) ≤ D*(1928814/1000000:ℝ)^R)
    (hr : 0 < r) (hK : 0 < K) (hD : 0 < D)
    (hl : ∀ i, 0 ≤ p i) (hu : ∀ i, p i ≤ a i) (hp : HasSum p u) :
    u ≤ (K+D)*r^R + Real.sqrt ((K+D)*(1928814/1000000:ℝ)^R * ∑' i, p i ^ 2) := by
  have hq : Summable (fun m => p m ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) ?_ (hp.mul_right u).summable
    intro i
    have hx := hp.summable.sum_le_tsum {i} (fun j _ => hl j)
    rw [sum_singleton,hp.tsum_eq] at hx
    rw [sq]
    exact mul_le_mul_of_nonneg_left hx (hl i)
  refine (list_control ha ht hc hl hu hp).trans (add_le_add ?_ (Real.sqrt_le_sqrt ?_))
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD.le) (by positivity)
  · exact mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK.le) (by positivity))
      (hq.sum_le_tsum _ (fun _ _ => sq_nonneg _)) (by positivity) (by positivity)

theorem terminal_compressed (r : ℝ) (hr : 964407/1000000 < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ R ≥ 8, ∀ {a p : ℕ → ℝ} {u v : ℝ},
      (∀ j, HasDensity (Member j) (a j)) → HasDensity Reaches v →
      (∀ j, 0 ≤ p j) → (∀ j, p j ≤ a j) → HasSum p u →
      u ≤ K*r^R + Real.sqrt (K*(1928814/1000000:ℝ)^R * ∑' j, p j ^ 2) := by
  obtain ⟨D,hD,hc⟩ := tags_card
  obtain ⟨K,hK,ht⟩ := mass_tail r hr
  refine ⟨K+D,by positivity,?_⟩
  intro R hR a p u v hd hs
  exact list_tsum (branch_sum hd hs) (ht R hR a v hd hs).2 (hc R) (by linarith) hK hD

theorem submass_compressed (r : ℝ) (hr : 964407/1000000 < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ R ≥ 8, ∀ {a p : ℕ → ℝ} {u : ℝ},
      (∀ m, HasDensity (Component m) (a m)) → HasSum a 1 →
      (∀ m, 0 ≤ p m) → (∀ m, p m ≤ a m) → HasSum p u →
      u ≤ K*r^R + Real.sqrt (K*(1928814/1000000:ℝ)^R * ∑' m, p m ^ 2) := by
  obtain ⟨D,hD,hc⟩ := labels_card
  obtain ⟨K,hK,ht⟩ := representatives_tail r hr
  refine ⟨K+D,by positivity,?_⟩
  intro R hR a p u hd hs
  exact list_tsum hs (ht R hR a hd) (hc R least least_persistent) (by linarith) hK hD

end Collatz.Barrier.Strong.Factor.Tight
