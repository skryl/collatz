import Collatz.PhasePredBound

/-!
# Best endpoint predictors

Optimize over integer-valued rules after seeing the endpoint. The
maximum is attained since the score is a bounded natural count.
-/

namespace Collatz.Phase

open Finset Function Filter Topology
open scoped Classical

private def Achieved (m N k s : ℕ) : Prop :=
  ∃ A : ℕ → Finset ℕ, (∀ y, (A y).card ≤ m) ∧ count (Predicted k A) N = s

private noncomputable def bestCount (m N k : ℕ) :=
  Nat.findGreatest (Achieved m N k) N

noncomputable def best (m N k : ℕ) := (bestCount m N k : ℝ)/N

theorem best_nonneg (m N k : ℕ) : 0 ≤ best m N k := by
  unfold best
  positivity

theorem best_attained (m N k : ℕ) :
    ∃ A : ℕ → Finset ℕ, (∀ y, (A y).card ≤ m) ∧ best m N k = accuracy N k A := by
  let E := fun _ : ℕ => (∅ : Finset ℕ)
  have he : Achieved m N k (count (Predicted k E) N) := ⟨E,fun _ => Nat.zero_le _,rfl⟩
  have hn : Achieved m N k (bestCount m N k) :=
    Nat.findGreatest_spec (Collatz.count_le _ _) he
  obtain ⟨A,hA,hE⟩ := hn
  exact ⟨A,hA, by rw [best,accuracy,hE]⟩

theorem le_best (N k : ℕ) {m : ℕ} {A : ℕ → Finset ℕ} (ha : ∀ y, (A y).card ≤ m) :
    accuracy N k A ≤ best m N k := by
  have ht : Achieved m N k (count (Predicted k A) N) := ⟨A,ha,rfl⟩
  have hu : count (Predicted k A) N ≤ bestCount m N k :=
    Nat.le_findGreatest (Collatz.count_le _ _) ht
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hu) (Nat.cast_nonneg _)

theorem best_mono {i j : ℕ} (h : i ≤ j) (N k : ℕ) : best i N k ≤ best j N k := by
  obtain ⟨A,hA,he⟩ := best_attained i N k
  rw [he]
  exact le_best N k (fun y => (hA y).trans h)

theorem best_upper (m : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ K : ℕ, ∀ N ≥ K, ∀ k ≥ K,
      best m N k < listCap m * (1-totalMass*admitted N k) + ε := by
  obtain ⟨K,hK⟩ := accuracy_bound m he
  refine ⟨K,?_⟩
  intro N hN k hk
  obtain ⟨A,hA,ht⟩ := best_attained m N k
  rw [ht]
  exact hK N hN k hk A hA

theorem best_single (N k : ℕ) : ∃ f : ℕ → ℕ,
    best 1 N k =
      (count (fun n => oddInputs k n = f (shortcut^[k] n)) N : ℝ)/N := by
  obtain ⟨A,hA,ht⟩ := best_attained 1 N k
  let f := fun y => (A y).toList.getD 0 0
  refine ⟨f,le_antisymm ?_ ?_⟩
  · rw [ht]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Nat.cast_le.mpr
    apply count_mono
    intro n _ _ hp
    obtain ⟨i,hi,hj⟩ := List.mem_iff_getElem.mp (mem_toList.mpr hp)
    have ha := hi.trans_le ((length_toList _).le.trans (hA _))
    have hz : i = 0 := by omega
    subst i
    exact (hj.symm.trans (List.getD_eq_getElem _ _ hi).symm)
  have hu := le_best N k (m := 1) (A := fun y => {f y}) (fun y => by simp)
  have hd : Predicted k (fun y => {f y}) = (fun n => oddInputs k n = f (shortcut^[k] n)) :=
    funext fun n => propext mem_singleton
  rwa [accuracy,hd] at hu

theorem best_linear (m N k : ℕ) : best m N k ≤ m * best 1 N k := by
  obtain ⟨A,hA,ht⟩ := best_attained m N k
  let D := fun i y => ({(A y).toList.getD i 0} : Finset ℕ)
  have hh : count (Predicted k A) N ≤ ∑ i ∈ range m, count (Predicted k (D i)) N := by
    refine le_trans (card_le_card ?_) (card_biUnion_le (s := range m)
      (t := fun i => anchors (Predicted k (D i)) N))
    intro n hn
    obtain ⟨hl,hu,hp⟩ := mem_anchors.mp hn
    obtain ⟨i,hi,hj⟩ := List.mem_iff_getElem.mp (mem_toList.mpr hp)
    have ha := hi.trans_le ((length_toList _).le.trans (hA _))
    refine mem_biUnion.mpr ⟨i,mem_range.mpr ha,mem_anchors.mpr ⟨hl,hu,?_⟩⟩
    exact mem_singleton.mpr (hj.symm.trans (List.getD_eq_getElem _ _ hi).symm)
  rw [ht]
  refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr hh) (Nat.cast_nonneg _)).trans ?_
  rw [Nat.cast_sum,sum_div]
  refine (sum_le_sum (g := fun _ => best 1 N k) (fun i _ =>
    le_best N k (A := D i) (fun _ => by simp [D]))).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul]

theorem best_endpoint_constant (N k j : ℕ) :
    (count (fun n => oddInputs k n = j) N : ℝ)/N ≤ best 1 N k := by
  have hu := le_best N k (m := 1) (A := fun _ => {j}) (fun _ => by simp)
  have hd : Predicted k (fun _ => {j}) = (fun n => oddInputs k n = j) :=
    funext fun n => propext mem_singleton
  rwa [accuracy,hd] at hu

end Collatz.Phase
