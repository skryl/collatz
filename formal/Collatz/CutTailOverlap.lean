import Collatz.CutTailRoots

/-!
# Counting two overlapping first-gap classes
The first inverse gap 1 only occurs in two classes mod 9. The part
of gap 3 outside them requires a second gap in {2,4,5,...}.
-/

namespace Collatz.Cut.Tail

open Finset
open scoped Classical

private theorem overlap_project {a y z : ℕ} {s : Finset ℕ}
    (hy : 2^3*y ≡ 3*z+1 [MOD 3^(a+2)]) (hz : z%3^(a+1) ∈ s) :
    y%3^(a+2) ∈ project (a+1) 3 s := by
  refine mem_biUnion.mpr ⟨_, hz, mem_filter.mpr ⟨mem_range.mpr
    (Nat.mod_lt _ (by positivity)), ?_⟩⟩
  have hu : 3*(z%3^(a+1)) ≡ 3*z [MOD 3^(a+2)] := by
    rw [pow_succ']
    exact (Nat.mod_modEq _ _).mul_left' 3
  exact ((Nat.mod_modEq _ _).mul_left (2^3)).trans (hy.trans (hu.add_right 1).symm)

private def twins (a : ℕ) :=
  ((range (3^a)).image fun t => 9*t+2) ∪ ((range (3^a)).image fun t => 9*t+8)

private theorem card_twins (a : ℕ) : (twins a).card ≤ 2*3^a := by
  unfold twins
  refine (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans ?_)
  rw [card_range, two_mul]

private theorem mem_twins {a y : ℕ} (hl : y < 3^(a+2)) (h : y%9 = 2 ∨ y%9 = 8) :
    y ∈ twins a := by
  rw [pow_add] at hl
  norm_num at hl
  rw [twins, mem_union]
  rcases h with h|h
  · exact Or.inl (mem_image.mpr ⟨y/9, mem_range.mpr (by omega), by omega⟩)
  · exact Or.inr (mem_image.mpr ⟨y/9, mem_range.mpr (by omega), by omega⟩)

private theorem gap_class {a y z e : ℕ}
    (hy : 2^e*y ≡ 3*z+1 [MOD 3^(a+2)]) :
    2^e*y % 9 = (3*z+1)%9 := by
  exact hy.of_dvd (show 3^2 ∣ 3^(a+2) from pow_dvd_pow _ (by omega))

private theorem overlap_second {a z v e : ℕ} (hz : z%3 = 1) (he : 0 < e)
    (hv : 2^e*z ≡ 3*v+1 [MOD 3^(a+1)]) :
    e = 2 ∨ ∃ j, e = j+4 := by
  have hh := hv.of_dvd (dvd_pow_self 3 (by omega : a+1 ≠ 0))
  change 2^e*z%3 = (3*v+1)%3 at hh
  by_cases h : e = 1 ∨ e = 3
  · rcases h with h|h <;> norm_num [h] at hh <;> omega
  · by_cases h₂ : e = 2
    · exact Or.inl h₂
    · exact Or.inr ⟨e-4, by omega⟩

theorem count_overlap {x : ℝ} (hx : 1/2 ≤ x) (a : ℕ) :
    ∃ m : ℕ, (roots (a+2) x).card ≤ 2*3^a +
      (roots (a+1) (child x 2)).card +
      (roots a (child (child x 3) 2)).card +
      (∑ i ∈ range m, (roots (a+1) (child x (i+4))).card) +
      (∑ i ∈ range m, (roots a (child (child x 3) (i+4))).card) := by
  let U := fun e => project (a+1) e (roots (a+1) (child x e))
  let V := fun e => project (a+1) 3 (project a e (roots a (child (child x 3) e)))
  let base := twins a ∪ U 2 ∪ V 2
  have hh (y : ℕ) : ∃ i : ℕ, y ∈ roots (a+2) x →
      y ∈ base ∨ y ∈ U (i+4) ∨ y ∈ V (i+4) := by
    by_cases h : y ∈ roots (a+2) x
    · obtain ⟨hl,hy⟩ := mem_roots.mp h
      by_cases ht : y%9 = 2 ∨ y%9 = 8
      · exact ⟨0, fun _ => Or.inl (mem_union_left _ (mem_union_left _ (mem_twins hl ht)))⟩
      cases hy with
      | nil hn => linarith
      | @step _ e _ z _ he ht' hz =>
        have hu := project_mem ht' hz
        rw [Nat.mod_eq_of_lt hl] at hu
        have hc := gap_class ht'
        have hcases : e = 1 ∨ e = 2 ∨ e = 3 ∨ e = e-4+4 ∧ 4 ≤ e := by omega
        rcases hcases with rfl|rfl|rfl|h4
        · have hz' := hz.unit (by unfold child; norm_num; linarith)
          norm_num at hc
          omega
        · exact ⟨0,fun _ => Or.inl (mem_union_left _ (mem_union_right _ hu))⟩
        · have hz' : z%3 = 1 := by norm_num at hc; omega
          cases hz with
          | nil hn => unfold child at hn; norm_num at hn; linarith
          | @step _ f _ v _ hf hf' hv =>
            have hv' := overlap_project ht' (project_mem hf' hv)
            rw [Nat.mod_eq_of_lt hl] at hv'
            rcases overlap_second hz' hf hf' with rfl|⟨i,rfl⟩
            · exact ⟨0, fun _ => Or.inl (mem_union_right _ hv')⟩
            · exact ⟨i, fun _ => Or.inr (Or.inr hv')⟩
        · refine ⟨e-4, fun _ => Or.inr (Or.inl ?_)⟩
          rw [← h4.1]
          exact hu
    exact ⟨0, fun hy => (h hy).elim⟩
  choose f hf using hh
  let m := (roots (a+2) x).sup f + 1
  have hu : roots (a+2) x ⊆ base ∪ (range m).biUnion (fun i => U (i+4)) ∪
      (range m).biUnion (fun i => V (i+4)) := by
    intro y hy
    have hfm : f y ∈ range m := mem_range.mpr (Nat.lt_succ_of_le (le_sup hy))
    rcases hf y hy with hb|hb|hb
    · exact mem_union_left _ (mem_union_left _ hb)
    · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨f y,hfm,hb⟩))
    · exact mem_union_right _ (mem_biUnion.mpr ⟨f y,hfm,hb⟩)
  have hU (e : ℕ) : (U e).card ≤ (roots (a+1) (child x e)).card := card_project _ _ _
  have hV (e : ℕ) : (V e).card ≤ (roots a (child (child x 3) e)).card :=
    (card_project _ _ _).trans (card_project _ _ _)
  refine ⟨m,(card_le_card hu).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_))⟩
  · refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
    · refine (card_union_le _ _).trans (Nat.add_le_add ?_ (hV 2))
      exact (card_union_le _ _).trans (Nat.add_le_add (card_twins a) (hU 2))
    · exact card_biUnion_le.trans (sum_le_sum (fun i _ => hU _))
  · exact card_biUnion_le.trans (sum_le_sum (fun i _ => hV _))

end Collatz.Cut.Tail
