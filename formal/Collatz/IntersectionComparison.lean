import Collatz.IntersectionLabel

/-!
# Finite comparison of two arbitrary paths with observations at first entrance
-/

namespace Collatz.Intersection

open Finset Filter Topology Clock Mean Function
open scoped Classical

open Phase

/-- Ordered pairs meeting within their respective time budgets. -/
noncomputable def pairs (f g : ℕ → ℕ) (k l N : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 N ×ˢ Icc 1 N).filter fun p => Intersect f g k l p.1 p.2

noncomputable def probability (f g : ℕ → ℕ) (N k l : ℕ) : ℝ :=
  ((pairs f g k l N).card : ℝ)/(N:ℝ)^2

variable {f g : ℕ → ℕ} {R N k l : ℕ}

theorem extend {i j x y : ℕ} (h : Intersect f g i j x y)
    (hi : i ≤ k) (hj : j ≤ l) : Intersect f g k l x y := by
  obtain ⟨a,ha,b,hb,he⟩ := h
  exact ⟨a,ha.trans hi,b,hb.trans hj,he⟩

private theorem exceptional (A B : Finset (ℕ × ℕ)) (h :
    A ⊆ B ∪ matching (first R) (first R) N ∪
    (anchors (fun n => first R n = 0) N ×ˢ Icc 1 N) ∪
    (Icc 1 N ×ˢ anchors (fun n => first R n = 0) N)) :
    (A.card:ℝ)/(N:ℝ)^2 ≤ (B.card:ℝ)/(N:ℝ)^2 + matchRate (first R) (first R) N +
      2*frequency (first R) N 0 := by
  let S := anchors (fun n => first R n = 0) N
  let C := matching (first R) (first R) N
  have hc : A.card ≤ B.card+C.card+(S ×ˢ Icc 1 N).card+(Icc 1 N ×ˢ S).card :=
    (card_le_card h).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right ((card_union_le _ _).trans
        (Nat.add_le_add_right (card_union_le _ _) _)) _))
  rw [card_product, card_product, Nat.card_Icc, Nat.add_sub_cancel] at hc
  have h' : (A.card:ℝ) ≤ B.card + (C.card:ℝ) + (S.card:ℝ)*N + (N:ℝ)*S.card :=
    by exact_mod_cast hc
  refine le_trans (div_le_div_of_nonneg_right h' (sq_nonneg _)) ?_
  change _ ≤ (B.card:ℝ)/(N:ℝ)^2 + (C.card:ℝ)/(N:ℝ)^2 + 2*((S.card:ℝ)/N)
  by_cases hn : N = 0
  · simp [hn]
  exact le_of_eq (by have : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn; field_simp; ring)

theorem compare (hf : Allowed f) (hg : Allowed g) (R : ℕ) :
    ∃ M : ℕ, ∀ N k l : ℕ,
      matchRate (label f R M 0 k 0) (label g R M 0 l 1) N ≤ probability f g N k l ∧
      probability f g N k l ≤ matchRate (label f R 0 M k 0) (label g R 0 M l 1) N +
        matchRate (first R) (first R) N + 2*frequency (first R) N 0 := by
  obtain ⟨M,hM⟩ := finite_comparison hf hg R
  refine ⟨M,?_⟩
  intro N k l
  constructor
  · refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_)) (sq_nonneg _)
    rintro ⟨x,y⟩ h
    obtain ⟨hxy,he⟩ := mem_filter.mp h
    obtain ⟨⟨hx,i,hi,hi'⟩,⟨hy,j,hj,hj'⟩,he'⟩ := (label_match hf hg).mp he
    exact mem_filter.mpr ⟨hxy,extend ((hM i j x y hx hy).1 he' hi' hj') hi hj⟩
  apply exceptional
  rintro ⟨x,y⟩ h
  obtain ⟨hxy,he⟩ := mem_filter.mp h
  obtain ⟨hx,hy⟩ := mem_product.mp hxy
  obtain ⟨hl,hu⟩ := mem_Icc.mp hx
  obtain ⟨hl',hu'⟩ := mem_Icc.mp hy
  by_cases hy' : Lands R y
  · apply mem_union_left
    by_cases hx' : Lands R x
    · apply mem_union_left
      rcases (hM k l x y hl hl').2 hx' hy' he with hf' | ⟨hi,hj,he'⟩
      · exact mem_union_right _ (mem_filter.mpr ⟨hxy,hf'⟩)
      apply mem_union_left
      refine mem_filter.mpr ⟨hxy, (label_match hf hg).mpr ?_⟩
      exact ⟨⟨hl,k+M,le_rfl,hi⟩,⟨hl',l+M,le_rfl,hj⟩,he'⟩
    exact mem_union_right _ (mem_product.mpr ⟨mem_anchors.mpr ⟨hl,hu,first_zero hx'⟩,hy⟩)
  exact mem_union_right _ (mem_product.mpr ⟨hx,mem_anchors.mpr ⟨hl',hu',first_zero hy'⟩⟩)

/-- Two independent starts, two maps and two inclusive deadlines. The error
tends to zero uniformly, even if the times are chosen after seeing the sample
size. This does not assume eventual periodicity or convergence. -/
theorem intersection_uniform {a : ℕ → ℝ} (hf : Allowed f) (hg : Allowed g)
    (hd : ∀ z, HasDensity (Branch.Component z) (a z)) (hs : HasSum a 1)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ k l, |probability f g N k l -
      (∑' m, a m ^ 2) * profile f N k * profile g N l| < ε := by
  have he' : 0 < ε/8 := by positivity
  obtain ⟨R,hR⟩ := (small_atoms he').exists
  obtain ⟨M,hM⟩ := compare hf hg R
  filter_upwards [matching_uniform hf hg hd hs he' hR M 0,
    matching_uniform hf hg hd hs he' hR 0 M, hR] with N h₁ h₂ h₃
  intro k l
  obtain ⟨hl,hu⟩ := hM N k l
  have h₄ := first_match_bound he'.le h₃
  apply abs_lt.mpr
  constructor
  · linarith only [hl, (abs_le.mp (h₁ k l)).1, he]
  · linarith only [hu, (abs_le.mp (h₂ k l)).2, h₄, h₃ 0, he]

end Collatz.Intersection
