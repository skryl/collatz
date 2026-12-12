import Collatz.PhasePredList
import Collatz.PhaseCoincidenceAtom
import Collatz.PhasePredTail

/-!
# Information about the odd count in a fully observed endpoint

Choose any list of m guesses after seeing the endpoint. The proportion
correct on periodic endpoints vanishes. The remaining proportion is at
most a factor 1−3⁻ᵐ of the total transient mass, with vanishing additive
error uniformly over all selectors and lists.
-/

namespace Collatz.Phase

open Finset Function Filter Topology Mean Clock
open scoped Classical

private theorem count_list (k N y : ℕ) (A : ℕ → Finset ℕ) :
    count (fun n => shortcut^[k] n = y ∧ Predicted k A n) N ≤
      ∑ j ∈ A y, count (fun n => shortcut^[k] n = y ∧ k+oddInputs k n=k+j) N := by
  let R := fun j n => shortcut^[k] n = y ∧ k+oddInputs k n=k+j
  refine le_trans (card_le_card ?_) (card_biUnion_le (s := A y) (t := fun j => anchors (R j) N))
  intro n hn
  obtain ⟨hl,hu,hy,hp⟩ := mem_anchors.mp hn
  unfold Predicted at hp
  rw [hy] at hp
  exact mem_biUnion.mpr ⟨_,hp,mem_anchors.mpr ⟨hl,hu,hy,rfl⟩⟩

theorem fixed_list_bound (y m : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ k, ∀ A : ℕ → Finset ℕ, (A y).card ≤ m →
    (count (fun n => shortcut^[k] n = y ∧ Predicted k A n) N : ℝ)/N ≤ ε := by
  let δ := ε / ((m : ℝ)+1)
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [periodic_atom y hd] with N hN k A ha
  apply (div_le_div_of_nonneg_right (Nat.cast_le.mpr (count_list k N y A))
    (Nat.cast_nonneg N)).trans
  rw [Nat.cast_sum,sum_div]
  refine (sum_le_sum (g := fun _ => δ) (fun j _ => (hN k (k+j)).le)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hu : ((m:ℝ)+1)*δ = ε := by unfold δ; field_simp
  exact (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr ha).trans
    (le_add_of_nonneg_right zero_le_one)) hd.le).trans_eq hu

private theorem count_periodic_list (k N B : ℕ) (A : ℕ → Finset ℕ) :
    count (fun n => shortcut^[k] n ∈ periodicPts shortcut ∧ Predicted k A n) N ≤
      count (fun n => ∃ y ≥ B, y ∈ periodicPts collatz ∧ ReachesTarget y n) N +
      ∑ y ∈ range B, count (fun n => shortcut^[k] n = y ∧ Predicted k A n) N := by
  let R := fun y n => shortcut^[k] n = y ∧ Predicted k A n
  let P := fun n => ∃ y ≥ B, y ∈ periodicPts collatz ∧ ReachesTarget y n
  let Q := fun n => shortcut^[k] n < B ∧ Predicted k A n
  refine le_trans ?_ (Nat.add_le_add_left (show count Q N ≤ _ from ?_) (count P N))
  · refine le_trans ?_ (count_or_le P Q N)
    apply count_mono
    intro n hn _ h
    rcases lt_or_ge (shortcut^[k] n) B with hu | hu
    · exact .inr ⟨hu,h.2⟩
    exact .inl ⟨_,hu,shortcut_periodic (Bias.iter_pos hn _) h.1,⟨_,Deadline.exact_time k n⟩⟩
  refine le_trans (card_le_card ?_) (card_biUnion_le (s := range B) (t := fun y => anchors (R y) N))
  intro n hn
  obtain ⟨hl,hu,hb,hp⟩ := mem_anchors.mp hn
  exact mem_biUnion.mpr ⟨_,mem_range.mpr hb,mem_anchors.mpr ⟨hl,hu,rfl,hp⟩⟩

theorem periodic_list_bound (m : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ k, ∀ A : ℕ → Finset ℕ, (∀ y, (A y).card ≤ m) →
    (count (fun n => shortcut^[k] n ∈ periodicPts shortcut ∧ Predicted k A n) N : ℝ)/N < ε := by
  obtain ⟨B,hB⟩ := periodic_tail (half_pos he)
  let δ := (ε/2) / ((B:ℝ)+1)
  have hd : 0 < δ := by unfold δ; positivity
  have hf : ∀ᶠ N : ℕ in atTop, ∀ y ∈ range B, ∀ k, ∀ A : ℕ → Finset ℕ, (A y).card ≤ m →
      (count (fun n => shortcut^[k] n = y ∧ Predicted k A n) N : ℝ)/N ≤ δ :=
    (eventually_all_finset _).mpr fun y _ => fixed_list_bound y m hd
  filter_upwards [hB,hf] with N hN ht k A ha
  apply (div_le_div_of_nonneg_right (Nat.cast_le.mpr (count_periodic_list k N B A))
    (Nat.cast_nonneg N)).trans_lt
  rw [Nat.cast_add,add_div,Nat.cast_sum,sum_div]
  refine lt_of_lt_of_eq (add_lt_add_of_lt_of_le hN ?_) (add_halves ε)
  refine (sum_le_sum (g := fun _ => δ) (fun y hy => ht y hy k A (ha y))).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  have hu : ((B:ℝ)+1)*δ = ε/2 := by unfold δ; field_simp
  linarith only [hu,hd]

theorem accuracy_bound (m : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ K : ℕ, ∀ N ≥ K, ∀ k ≥ K, ∀ A : ℕ → Finset ℕ, (∀ y, (A y).card ≤ m) →
      accuracy N k A < listCap m * (1-totalMass*admitted N k) + ε := by
  have hd : 0 < ε/3 := by positivity
  obtain ⟨K,hK⟩ := list_bound hd
  obtain ⟨L,hL⟩ := eventually_atTop.mp ((periodic_list_bound m hd).and (transient_profile hd))
  refine ⟨K+L,?_⟩
  intro N hN k hk A ha
  let P := fun n => shortcut^[k] n ∈ periodicPts shortcut
  have hr : accuracy N k A ≤
      (count (fun n => P n ∧ Predicted k A n) N : ℝ)/N +
      (count (fun n => ¬P n ∧ Predicted k A n) N : ℝ)/N := by
    rw [← add_div,← Nat.cast_add]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Nat.cast_le.mpr
    refine le_trans (count_mono ?_) (count_or_le _ _ _)
    intro n _ _ hp
    exact (em (P n)).imp (fun h => ⟨h,hp⟩) (fun h => ⟨h,hp⟩)
  obtain ⟨hp,ht⟩ := hL N (by omega)
  have hz := hK N (by omega) k (by omega) m A ha (fun y => y ∉ periodicPts shortcut)
  have hh := mul_le_mul_of_nonneg_left (abs_lt.mp (ht k)).2.le (listCap_mem m).1
  have hu := mul_le_of_le_one_left hd.le (listCap_mem m).2
  apply hr.trans_lt
  unfold P
  linarith only [hp k A ha,hz,hh,hu]

end Collatz.Phase
