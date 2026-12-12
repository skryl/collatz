import Collatz.PhasePredWeight
import Collatz.PhaseVisits
import Collatz.BiasPower

/-!
# List prediction under arbitrary endpoint selection

After seeing the entire endpoint one may choose any list of at most
m possible values of the odd count. The bound holds uniformly even
when m and the selector are allowed to vary with the deadline.
-/

namespace Collatz.Phase

open Finset Function Filter Topology Mean
open scoped Classical

def Predicted (k : ℕ) (A : ℕ → Finset ℕ) (n : ℕ) :=
  oddInputs k n ∈ A (shortcut^[k] n)

noncomputable def accuracy (N k : ℕ) (A : ℕ → Finset ℕ) :=
  (count (Predicted k A) N : ℝ)/N

private noncomputable def value (P : ℕ → Prop) (m : ℕ) (A : ℕ → Finset ℕ) (y j : ℕ) :=
  if 0 < y ∧ P y then listCap m - listWeight (A y) j else 0

private theorem value_mem (P : ℕ → Prop) {m : ℕ} {A : ℕ → Finset ℕ}
    (ha : ∀ y, (A y).card ≤ m) (y j : ℕ) : value P m A y j ∈ Set.Icc (0:ℝ) 1 := by
  rw [value]
  split
  · exact ⟨sub_nonneg.mpr (listWeight_le (ha y) j),
      (sub_le_self _ (listWeight_nonneg _ _)).trans (listCap_mem _).2⟩
  simp

private theorem value_step (P : ℕ → Prop) (m : ℕ) (A : ℕ → Finset ℕ) (k n : ℕ) :
    let y := shortcut^[k] n
    let j := oddInputs k n
    3 * value P m A y j - Raised (value P m A) y j =
      2 * (listCap m * flag (fun n => P (shortcut^[k] n)) n -
        flag (fun n => P (shortcut^[k] n) ∧ Predicted k A n) n) := by
  have hx : 0 < shortcut^[k] n ↔ 0 < n := by
    refine ⟨fun h => ?_,fun h => Bias.iter_pos h k⟩
    by_contra! hn
    have hz : shortcut^[k] 0 = 0 := IsFixedPt.iterate (show IsFixedPt shortcut 0 from rfl) k
    rw [Nat.eq_zero_of_le_zero hn,hz] at h
    omega
  simp only [Raised,value,flag,Predicted,hx]
  by_cases h : 0 < n ∧ P (shortcut^[k] n)
  · have ht := listWeight_step (A (shortcut^[k] n)) (oddInputs k n)
    simp only [h,true_and,ite_true]
    linarith only [ht]
  simp only [← and_assoc,h,false_and,ite_false,mul_zero,sub_zero]

private theorem value_identity (P : ℕ → Prop) (m : ℕ) (A : ℕ → Finset ℕ) (N k : ℕ) :
    3 * pathSum (N+1) k (value P m A) - pathSum (N+1) k (Raised (value P m A)) =
      2 * (listCap m * (count (fun n => P (shortcut^[k] n)) N : ℝ) -
        count (fun n => P (shortcut^[k] n) ∧ Predicted k A n) N) := by
  rw [pathSum,pathSum,count_as_sum,count_as_sum,mul_sum,mul_sum,
    ← sum_sub_distrib,← sum_sub_distrib,mul_sum]
  exact sum_congr rfl fun n _ => value_step P m A k n

theorem list_bound {ε : ℝ} (he : 0 < ε) :
    ∃ K : ℕ, ∀ N ≥ K, ∀ k ≥ K, ∀ m : ℕ, ∀ A : ℕ → Finset ℕ, (∀ y, (A y).card ≤ m) →
      ∀ P : ℕ → Prop,
      (count (fun n => P (shortcut^[k] n) ∧ Predicted k A n) N : ℝ)/N ≤
        listCap m * ((count (fun n => P (shortcut^[k] n)) N : ℝ)/N) + ε := by
  obtain ⟨K,hK⟩ := path_shift he
  refine ⟨K+1,?_⟩
  intro N hN k hk m A ha P
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr (by omega)
  have hu := (abs_le.mp (hK N (by omega) k (by omega) _ (value_mem P ha))).2
  have hv : pathSum ((N+1)/3) k (value P m A) ≤ pathSum (N+1) k (value P m A) :=
    sum_le_sum_of_subset_of_nonneg (range_mono (Nat.div_le_self _ _))
      (fun _ _ _ => (value_mem P ha _ _).1)
  rw [← mul_div_assoc, div_le_iff₀ hn,add_mul,div_mul_cancel₀ _ hn.ne']
  linarith only [hu,hv,value_identity P m A N k,mul_pos he hn]

end Collatz.Phase
