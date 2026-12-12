import Collatz.PhaseParity

/-! # Exact finite bounds for the collision probability

Two independent starts are sampled with replacement in the same
positive interval. A uniform bound on each atom bounds their collision
probability. The two main cycle states give a matching lower estimate
when they carry asymptotically all mass.
-/

namespace Collatz.Phase

open Finset

/-- Ordered pairs of positive inputs agreeing at one observation time. -/
def collisions (k N : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 N ×ˢ Icc 1 N).filter fun p => shortcut^[k] p.1 = shortcut^[k] p.2

/-- The collision probability at time k, zero for an empty sample. -/
noncomputable def energy (k N : ℕ) : ℝ := ((collisions k N).card : ℝ) / (N:ℝ)^2

private theorem row_bound (k N : ℕ) :
    (collisions k N).card ≤ ∑ x ∈ Icc 1 N, count (fun n => shortcut^[k] n = shortcut^[k] x) N := by
  let R := fun x => ({x} : Finset ℕ) ×ˢ anchors (fun n => shortcut^[k] n = shortcut^[k] x) N
  have hs : collisions k N ⊆ (Icc 1 N).biUnion R := by
    rintro ⟨x,y⟩ h
    obtain ⟨hxy,he⟩ := mem_filter.mp h
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    refine mem_biUnion.mpr ⟨x,hx,mem_product.mpr ⟨mem_singleton_self x,?_⟩⟩
    exact mem_anchors.mpr ⟨(mem_Icc.mp hy).1,(mem_Icc.mp hy).2,he.symm⟩
  exact (card_le_card hs).trans (card_biUnion_le.trans (by simp [R,count]))

theorem energy_upper {N k : ℕ} {C : ℝ} (hp : 0 ≤ C)
    (h : ∀ y : ℕ, (count (fun n => shortcut^[k] n = y) N : ℝ)/N ≤ C) :
    energy k N ≤ C := by
  by_cases hn : N = 0
  · simpa [energy,hn] using hp
  have hn' : 0 < (N:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [energy, div_le_iff₀ (by positivity)]
  apply (Nat.cast_le (α:=ℝ) |>.mpr (row_bound k N)).trans
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ _x ∈ Icc 1 N, C * N := sum_le_sum fun x _ =>
      (div_le_iff₀ hn').mp (h (shortcut^[k] x))
    _ = _ := by rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring

private theorem square_subset (k N y : ℕ) :
    (anchors (fun n => shortcut^[k] n = y) N ×ˢ anchors (fun n => shortcut^[k] n = y) N) ⊆
      collisions k N := by
  rintro ⟨x,z⟩ h
  obtain ⟨hx,hz⟩ := mem_product.mp h
  obtain ⟨xl,xu,he⟩ := mem_anchors.mp hx
  obtain ⟨zl,zu,he'⟩ := mem_anchors.mp hz
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨xl,xu⟩,mem_Icc.mpr ⟨zl,zu⟩⟩,
    he.trans he'.symm⟩

theorem energy_lower (k N : ℕ) :
    ((count (fun n => shortcut^[k] n = 1) N : ℝ)/N)^2 +
      ((count (fun n => shortcut^[k] n = 2) N : ℝ)/N)^2 ≤ energy k N := by
  rw [div_pow, div_pow, ← add_div, energy]
  apply div_le_div_of_nonneg_right _ (by positivity)
  let A := anchors (fun n => shortcut^[k] n = 1) N
  let B := anchors (fun n => shortcut^[k] n = 2) N
  have hd : Disjoint (A ×ˢ A) (B ×ˢ B) := by
    rw [disjoint_left]
    intro p ha hb
    have he := (mem_anchors.mp (mem_product.mp ha).1).2.2
    have he' := (mem_anchors.mp (mem_product.mp hb).1).2.2
    exact (by decide : (1:ℕ) ≠ 2) (he.symm.trans he')
  have h := card_le_card (union_subset (square_subset k N 1) (square_subset k N 2))
  rw [card_union_of_disjoint hd, card_product, card_product] at h
  simp only [pow_two, count]
  exact_mod_cast h

/-- Split each collision according to the common endpoint. A uniform
atom bound suffices on the lower part, while the higher states can be
charged at a separate rate. -/
theorem energy_split {N k B : ℕ} {C ε : ℝ} (hc : 0 ≤ C) (he : 0 ≤ ε)
    (h : ∀ y : ℕ, (count (fun n => shortcut^[k] n = y) N : ℝ)/N ≤ C)
    (ht : ∀ y ≥ B, (count (fun n => shortcut^[k] n = y) N : ℝ)/N ≤ ε) :
    energy k N ≤ C * ((count (fun n => shortcut^[k] n < B) N : ℝ)/N) + ε := by
  by_cases hn : N = 0
  · rw [hn, energy, Nat.cast_zero, zero_pow (by decide), div_zero]
    exact add_nonneg (mul_nonneg hc (by positivity)) he
  have hn' : 0 < (N:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [energy, div_le_iff₀ (by positivity)]
  apply (Nat.cast_le (α:=ℝ) |>.mpr (row_bound k N)).trans
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ x ∈ Icc 1 N, ((if shortcut^[k] x < B then C * N else 0) + ε*N) := by
      apply sum_le_sum
      intro x _
      split
      · exact ((div_le_iff₀ hn').mp (h _)).trans (le_add_of_nonneg_right (by positivity))
      · rename_i hs
        rw [zero_add]
        exact (div_le_iff₀ hn').mp (ht _ (le_of_not_gt hs))
    _ = _ := by
      rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, Nat.card_Icc,
        Nat.add_sub_cancel, nsmul_eq_mul, nsmul_eq_mul]
      have hf : ((Icc 1 N).filter (fun n => shortcut^[k] n < B)) =
          anchors (fun n => shortcut^[k] n < B) N := by ext; simp [and_assoc]
      rw [hf, count]
      field_simp

end Collatz.Phase
