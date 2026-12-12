import Collatz.CutBlocks

/-!
# A factor of three in the cost of any integer translation
-/

namespace Collatz.Cut

open Finset Function Filter
open scoped Classical

variable {k a b i j q w u v r : ℕ} {p p' : ℕ × ℕ}

def tiles (i q : ℕ) : Finset (ℕ × ℕ) := {(i,q),(i+1,q),(i+1,q+1)}

theorem three_tiles (i q : ℕ) : (tiles i q).card = 3 := by
  simp [tiles]

private theorem tiling {t : ℕ × ℕ} (ht : t ∈ tiles i q) :
    (t.1 = i ∧ t.2 = q) ∨ (t.1 = i+1 ∧ t.2 = q) ∨ (t.1 = i+1 ∧ t.2 = q+1) := by
  simp only [tiles,mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl|rfl <;> simp

theorem Crossing.overlap (h : Crossing k a b p i q u) (h' : Crossing k a b p' j w v)
    {t : ℕ × ℕ} (ht : t ∈ tiles i q) (ht' : t ∈ tiles j w) : p = p' := by
  have hl := tiling ht
  have hr := tiling ht'
  rcases lt_trichotomy q w with e|e|e
  · rw [show w = q+1 by omega] at h'
    rcases show j = i ∨ j = i+1 by omega with rfl|e'
    · exact (h.vertical h').elim
    · rw [e'] at h'
      exact (h.diagonal h').elim
  · subst w
    exact h.same h' (by omega) (by omega)
  · rw [show q = w+1 by omega] at h
    rcases show i = j ∨ i = j+1 by omega with rfl|e'
    · exact (h'.vertical h).elim
    · rw [e'] at h
      exact (h'.diagonal h).elim

def triangle (k : ℕ) : Finset (ℕ × ℕ) :=
  (range (k+1)).biUnion fun j => ({j} : Finset ℕ) ×ˢ range j

theorem triangle_card (k : ℕ) : (triangle k).card ≤ (k+1)*k/2 := by
  apply card_biUnion_le.trans
  simp only [card_product,card_singleton,one_mul,card_range,Finset.sum_range_id,
    Nat.add_sub_cancel,le_refl]

theorem tiles_subset (hi : i < k) (hq : q < i) : tiles i q ⊆ triangle k := by
  intro t ht
  have := tiling ht
  exact mem_biUnion.mpr ⟨t.1,mem_range.mpr (by omega),
    mem_product.mpr ⟨mem_singleton.mpr rfl,mem_range.mpr (by omega)⟩⟩

theorem packing {S U : Finset (ℕ × ℕ)}
    (h : ∀ p ∈ S, ∃ i q u, Crossing k a b p i q u ∧ tiles i q ⊆ U) :
    S.card * 3 ≤ U.card := by
  choose! i q u hs using h
  let A := fun p => tiles (i p) (q p)
  have hp : Set.PairwiseDisjoint (S : Set (ℕ × ℕ)) A := by
    intro p h₁ p' h₂ h₃
    exact disjoint_left.mpr fun _ ht ht' =>
      h₃ ((hs p h₁).1.overlap (hs p' h₂).1 ht ht')
  have hsub : S.biUnion A ⊆ U := by
    intro t ht
    obtain ⟨p,hn,ht⟩ := mem_biUnion.mp ht
    exact (hs p hn).2 ht
  have hc := card_le_card hsub
  rw [card_biUnion hp] at hc
  simpa [A,three_tiles] using hc

theorem shared_sixth (k r : ℕ) : (shared k r).card ≤ k*(k+1)/6 := by
  have hp : (shared k r).card * 3 ≤ (triangle k).card := by
    apply packing (k := k) (a := 1) (b := r)
    intro p h
    obtain ⟨i,q,u,hi,hq,he⟩ := share_crossing h
    exact ⟨i,q,u,he,tiles_subset hi hq⟩
  have ht := triangle_card k
  rw [Nat.mul_comm (k+1) k] at ht
  omega

/-- The bound is simultaneous for every choice of retained odd counts. -/
theorem translated_sixth (k r : ℕ) (J : ℕ → Prop) [DecidablePred J] :
    ((Trace.jointImage k r k).filter (fun p => J p.2)).card ≤
      ((Trace.jointImage k 0 k).filter (fun p => J p.2)).card + k*(k+1)/6 := by
  rw [translated_card_mod]
  exact Nat.add_le_add_left ((card_filter_le _ _).trans (shared_sixth _ _)) _

theorem joint_image_sixth (k r : ℕ) :
    (Trace.jointImage k r k).card ≤ (Trace.jointImage k 0 k).card + k*(k+1)/6 := by
  simpa only [filter_true] using translated_sixth k r (fun _ => True)

end Collatz.Cut
