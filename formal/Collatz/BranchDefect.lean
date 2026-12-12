import Collatz.BranchApplication

/-!
# One high odd change preserves any finite selection of orbits
-/

namespace Collatz.Branch

open Collatz.Mean Finset Filter Topology
open scoped Classical

/-- A perturbation at the single odd input root j. -/
def changed (j n : ℕ) : ℕ := if n = root j then 2*n else collatz n

def Visits (j b n : ℕ) : Prop := ∃ k, (changed j)^[k] n = b

theorem changed_eq (j n : ℕ) (h : n ≠ root j) : changed j n = collatz n :=
  ite_eq_right h

theorem changed_cycle (j : ℕ) :
    changed j (root j) = 2*root j ∧ changed j (2*root j) = root j := by
  have := root_le j
  exact ⟨by simp [changed], by rw [changed_eq _ _ (by omega)]; simp [collatz]⟩

theorem member_step {j n : ℕ} (hne : n ≠ root j) :
    Member j (collatz n) ↔ Member j n := by
  rw [member_target]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨k+1,hk⟩
  · rintro ⟨_ | k,hk⟩
    · exact (hne hk).elim
    · exact ⟨k,hk⟩

theorem unchanged {j n : ℕ} (hm : ¬ Member j n) (k : ℕ) :
    (changed j)^[k] n = collatz^[k] n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    have h : n ≠ root j := fun e => hm ⟨0,e⟩
    rw [Function.iterate_succ_apply, changed_eq _ _ h]
    exact ih (fun h' => hm ((member_step h).mp h'))

theorem changed_root (j n : ℕ) : Visits j (root j) n ↔ Member j n := by
  constructor
  · intro h
    by_contra hm
    obtain ⟨k,hk⟩ := h
    rw [unchanged hm] at hk
    exact hm (by rw [member_target]; exact ⟨k,hk⟩)
  · rw [member_target]
    rintro ⟨k,hk⟩
    induction k generalizing n with
    | zero => exact ⟨0,hk⟩
    | succ k ih =>
      by_cases h : n = root j
      · exact ⟨0,h⟩
      rw [Function.iterate_succ_apply] at hk
      obtain ⟨l,hl⟩ := ih _ hk
      exact ⟨l+1,by rw [Function.iterate_succ_apply,changed_eq _ _ h,hl]⟩

private theorem changed_member (j n : ℕ) : Member j (changed j n) ↔ Member j n := by
  by_cases he : n = root j
  · subst n
    rw [(changed_cycle j).1]
    exact iff_of_true ⟨1,by simp⟩ ⟨0,rfl⟩
  rw [changed_eq _ _ he,member_step he]

theorem changed_one (j n : ℕ) : Visits j 1 n ↔ Reaches n ∧ ¬ Member j n := by
  constructor
  · rintro ⟨k,hk⟩
    have hm : ¬Member j n := by
      intro h
      have h' : Member j ((changed j)^[k] n) := by
        clear hk
        induction k with
        | zero => exact h
        | succ k ih => rw [Function.iterate_succ_apply',changed_member]; exact ih
      rw [hk] at h'
      exact member_nonpower h' ⟨0,rfl⟩
    exact ⟨⟨k,(unchanged hm k).symm.trans hk⟩,hm⟩
  · rintro ⟨⟨k,hk⟩,hm⟩
    exact ⟨k,(unchanged hm k).trans hk⟩

theorem changed_density {j : ℕ} {h a : ℝ}
    (hh : HasDensity Reaches h) (ha : HasDensity (Member j) a) :
    HasDensity (Visits j 1) (h-a) := by
  apply (Tendsto.sub hh ha).congr
  intro X
  have he : anchors Reaches X = anchors (Visits j 1) X ∪ anchors (Member j) X := by
    ext n
    simp only [mem_union,mem_anchors,changed_one]
    have := @member_reaches j n
    tauto
  have hd : Disjoint (anchors (Visits j 1) X) (anchors (Member j) X) := by
    exact disjoint_left.mpr fun n hn hm =>
      ((changed_one j n).mp (mem_anchors.mp hn).2.2).2 (mem_anchors.mp hm).2.2
  simp only [count, he, card_union_of_disjoint hd, Nat.cast_add, add_div, add_sub_cancel_right]

/-- Both cycles have positive visiting density, and every iterate
from every start through N is exactly preserved. -/
theorem perturbation {h : ℝ} (hh : HasDensity Reaches h)
    (N : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ (j : ℕ) (δ : ℝ), N < root j ∧ 0 < δ ∧ δ < ε ∧ 0 < h-δ ∧
      (∀ n ≤ N, ∀ k : ℕ, (changed j)^[k] n = collatz^[k] n) ∧
      HasDensity (Visits j (root j)) δ ∧ HasDensity (Visits j 1) (h-δ) := by
  obtain ⟨a,ha⟩ := exists_masses
  have hd := fun j => (ha j).1
  have hv := (branch_sum hd hh).summable.tendsto_atTop_zero
  have hh' := hh.pos convergence_positive_density
  obtain ⟨L,hL⟩ := eventually_atTop.1
    (hv.eventually (gt_mem_nhds (lt_min hε hh')))
  let S := (range (N+1)).image tag
  let j := 3*(L + N + S.sup id + 1)
  have hj : 0 < a j := (pos_iff (hd j)).mpr (by dsimp [j]; omega)
  have hs := lt_min_iff.mp (hL j (by dsimp [j]; omega))
  refine ⟨j,a j,by have := root_le j; dsimp [j] at *; omega,
    hj,hs.1,sub_pos.mpr hs.2,?_,?_,changed_density hh (hd j)⟩
  · intro n hn k
    apply unchanged
    intro hm
    have ht : j ∈ S := mem_image.mpr ⟨n,mem_range.mpr (by omega),tag_eq hm⟩
    have hb : j ≤ S.sup id := le_sup (f := id) ht
    dsimp [j] at hb
    omega
  · rw [show Visits j (root j) = Member j by ext n; exact changed_root j n]
    exact hd j

end Collatz.Branch
