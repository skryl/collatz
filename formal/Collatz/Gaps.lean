import Collatz.Counts
import Mathlib.Data.Finset.Sort

/-!
# Exact counts from gaps between hits

For a window starting at `n`, a hit is a member of `[n, n+D)` satisfying `P`.
The anchors are 1 through `X`, so hits through `X+D-1` can matter.  After including
the sentinels 0 and `X+D`, each gap of length `g` contributes `g-D` misses, with
natural subtraction.  The argument needs no decision procedure for `P`.
-/

namespace Collatz

open Finset
open scoped Classical

/-- Sum of the truncated gap lengths between sentinels `a` and `b`.
The list argument holds the interior hits in increasing order. -/
def gapSum (D a b : ℕ) : List ℕ → ℕ
  | [] => b - a - D
  | c :: cs => c - a - D + gapSum D c b cs

/-- Equivalently, sum over consecutive pairs in the list with sentinels. -/
theorem gapSum_eq_zipWith (D a b : ℕ) (hits : List ℕ) :
    gapSum D a b hits =
      (List.zipWith (fun l r : ℕ => r - l - D) (a :: hits) (hits ++ [b])).sum := by
  induction hits generalizing a with
  | nil => simp [gapSum]
  | cons c cs ih => simp [gapSum, ih]

/-- A gap with no interior hit contributes precisely the anchors in `(a,b-D]`. -/
private theorem avoids_of_gap {P : ℕ → Prop} {D a b n : ℕ}
    (hgap : ∀ m, a < m → m < b → ¬ P m)
    (hn : n ∈ Ioc a (b - D)) : Avoids P D n := by
  obtain ⟨hl, hu⟩ := mem_Ioc.mp hn
  intro i hi
  exact hgap (n+i) (by omega) (by omega)

/-- Count avoiding windows lying strictly between two sentinels. -/
theorem card_avoids_between (P : ℕ → Prop) {D a b : ℕ} (hD : 1 ≤ D)
    (hits : List ℕ) (hs : hits.Pairwise (· < ·))
    (hm : ∀ m, m ∈ hits ↔ a < m ∧ m < b ∧ P m) :
    ((Ioc a (b - D)).filter (Avoids P D)).card = gapSum D a b hits := by
  induction hits generalizing a with
  | nil =>
    have hgap : ∀ m, a < m → m < b → ¬ P m := by
      intro m h₁ h₂ hp
      exact List.not_mem_nil ((hm m).mpr ⟨h₁, h₂, hp⟩)
    rw [filter_true_of_mem (fun _ h => avoids_of_gap hgap h), Nat.card_Ioc, gapSum]
    omega
  | cons c cs ih =>
    obtain ⟨hc, hcs⟩ := List.pairwise_cons.mp hs
    obtain ⟨hac, hcb, hpc⟩ := (hm c).mp List.mem_cons_self
    have hgap : ∀ m, a < m → m < c → ¬ P m := by
      intro m h₁ h₂ hp
      rcases List.mem_cons.mp ((hm m).mpr ⟨h₁, h₂.trans hcb, hp⟩) with he | he
      · exact h₂.ne he
      · exact (hc m he).not_ge h₂.le
    have htail : ∀ m, m ∈ cs ↔ c < m ∧ m < b ∧ P m := by
      intro m
      constructor
      · intro h
        exact ⟨hc m h, ((hm m).mp (List.mem_cons_of_mem c h)).2⟩
      · rintro ⟨h₁, h₂, hp⟩
        exact (List.mem_cons.mp ((hm m).mpr ⟨hac.trans h₁, h₂, hp⟩)).resolve_left h₁.ne'
    have hsplit : (Ioc a (b - D)).filter (Avoids P D) =
        Ioc a (c - D) ∪ (Ioc c (b - D)).filter (Avoids P D) := by
      ext n
      rw [mem_filter, mem_union, mem_filter]
      constructor
      · rintro ⟨hn, hav⟩
        obtain ⟨hl, hu⟩ := mem_Ioc.mp hn
        by_cases h : c < n
        · exact Or.inr ⟨mem_Ioc.mpr ⟨h, hu⟩, hav⟩
        · left
          apply mem_Ioc.mpr
          refine ⟨hl, ?_⟩
          by_contra! hbad
          have hn' : n + (c-n) = c := by omega
          exact hav (c-n) (by omega) (hn'.symm ▸ hpc)
      · rintro (hn | ⟨hn, hav⟩)
        · refine ⟨?_, avoids_of_gap hgap hn⟩
          obtain ⟨hl, hu⟩ := mem_Ioc.mp hn
          exact mem_Ioc.mpr ⟨hl, by omega⟩
        · obtain ⟨hl, hu⟩ := mem_Ioc.mp hn
          exact ⟨mem_Ioc.mpr ⟨hac.trans hl, hu⟩, hav⟩
    have hdis : Disjoint (Ioc a (c - D)) ((Ioc c (b - D)).filter (Avoids P D)) := by
      apply disjoint_left.mpr
      intro n hn hn'
      have h₁ := (mem_Ioc.mp hn).2
      have h₂ := (mem_Ioc.mp (mem_filter.mp hn').1).1
      omega
    rw [hsplit, card_union_of_disjoint hdis, Nat.card_Ioc, ih hcs htail, gapSum]
    omega

/-- The hits may be supplied as an unordered finite set. -/
theorem count_avoids_eq_gapSum_finset (P : ℕ → Prop) (X D : ℕ) (hD : 1 ≤ D)
    (hits : Finset ℕ) (hm : ∀ m, m ∈ hits ↔ 1 ≤ m ∧ m < X + D ∧ P m) :
    count (Avoids P D) X = gapSum D 0 (X + D) hits.sort := by
  have hlist : ∀ m, m ∈ hits.sort ↔ 0 < m ∧ m < X + D ∧ P m := by
    intro m
    rw [mem_sort, hm]
    rfl
  have h := card_avoids_between P hD hits.sort (sortedLT_sort hits).pairwise hlist
  rw [Nat.add_sub_cancel] at h
  have heq : Ioc 0 X = Icc 1 X := by
    ext n
    rw [mem_Ioc, mem_Icc]
    rfl
  rw [heq] at h
  exact h

/-- Exact gap formula for any predicate, including undecidable orbit properties. -/
theorem count_avoids_eq_gapSum (P : ℕ → Prop) (X D : ℕ) (hD : 1 ≤ D) :
    count (Avoids P D) X =
      gapSum D 0 (X + D) (anchors P (X + D - 1)).sort := by
  apply count_avoids_eq_gapSum_finset P X D hD
  intro m
  rw [mem_anchors]
  exact and_congr_right fun _ => and_congr_left fun _ => by omega

/-- Missed Collatz windows are the gaps between convergent starts. -/
theorem count_misses_eq_gapSum (X D : ℕ) (hD : 1 ≤ D) :
    count (Misses D) X =
      gapSum D 0 (X + D) (anchors Reaches (X + D - 1)).sort :=
  count_avoids_eq_gapSum Reaches X D hD

/-! ### Boundary checks -/

-- No hits. The sentinels alone account for all seven anchors.
example : count (Avoids (fun _ => False) 4) 7 = 7 := by
  rw [count_avoids_eq_gapSum_finset _ _ _ (by decide) ∅ (by simp)]
  simp [gapSum]

-- Supplied in reverse order, the hit at 8 covers the last two anchors,
-- even though the sample ends at 7. The uncovered anchors are 3, 4, 5.
example : count (Avoids (fun m => m = 2 ∨ m = 8) 3) 7 = 3 := by
  have hh : ∀ m, m ∈ ({8, 2} : Finset ℕ) ↔
      1 ≤ m ∧ m < 7 + 3 ∧ (m = 2 ∨ m = 8) := by
    intro m
    simp only [mem_insert, mem_singleton]
    omega
  rw [count_avoids_eq_gapSum_finset _ _ _ (by decide) _ hh]
  rw [Finset.pair_comm, Finset.sort_insert (· ≤ ·) (by simp) (by simp)]
  simp [gapSum]

-- An empty sample has no misses, even for the smallest positive width.
example (P : ℕ → Prop) : count (Avoids P 1) 0 = 0 := by
  rw [count_avoids_eq_gapSum _ _ _ (by decide)]
  simp [anchors, gapSum]

end Collatz
