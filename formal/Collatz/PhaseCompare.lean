import Collatz.PhaseEnergy

/-!
# Independent starts with arbitrary observations
-/

namespace Collatz.Phase

open Finset Filter Topology Clock Mean Function
open scoped Classical

/-- Two independent starts with arbitrary observations. -/
def matching (f g : ℕ → ℕ) (N : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 N ×ˢ Icc 1 N).filter fun p => f p.1 = g p.2

noncomputable def matchRate (f g : ℕ → ℕ) (N : ℕ) : ℝ :=
  ((matching f g N).card : ℝ) / (N:ℝ)^2

noncomputable def frequency (f : ℕ → ℕ) (N y : ℕ) : ℝ :=
  (count (fun n => f n = y) N : ℝ) / N

theorem frequency_sum (f : ℕ → ℕ) (N : ℕ) (s : Finset ℕ) :
    ∑ y ∈ s, (count (fun n => f n = y) N : ℝ)/N ≤ 1 := by
  let A := fun y => anchors (fun n => f n = y) N
  have hd : Set.PairwiseDisjoint (s : Set ℕ) A := by
    intro x _ y _ h
    apply disjoint_left.mpr
    intro n hnx hny
    exact h ((mem_anchors.mp hnx).2.2.symm.trans (mem_anchors.mp hny).2.2)
  have hs : s.biUnion A ⊆ Icc 1 N := by
    intro n hn
    obtain ⟨y,_,hy⟩ := mem_biUnion.mp hn
    obtain ⟨hl,hu,_⟩ := mem_anchors.mp hy
    exact mem_Icc.mpr ⟨hl,hu⟩
  have hb := card_le_card hs
  rw [card_biUnion hd,Nat.card_Icc,Nat.add_sub_cancel] at hb
  rw [← sum_div, ← Nat.cast_sum]
  exact div_le_one_of_le₀ (by exact_mod_cast hb) (by positivity)

theorem match_sum (f g : ℕ → ℕ) (N : ℕ) (s : Finset ℕ)
    (hs : ∀ n ∈ Icc 1 N, f n ∈ s) :
    matchRate f g N = ∑ y ∈ s, frequency f N y * frequency g N y := by
  let A := fun y => anchors (fun n => f n = y) N
  let B := fun y => anchors (fun n => g n = y) N
  let F := fun y => A y ×ˢ B y
  have hd : Set.PairwiseDisjoint (s : Set ℕ) F := by
    intro x _ y _ h
    apply disjoint_left.mpr
    intro n hnx hny
    exact h ((mem_anchors.mp (mem_product.mp hnx).1).2.2.symm.trans
      (mem_anchors.mp (mem_product.mp hny).1).2.2)
  have eq : matching f g N = s.biUnion F := by
    ext ⟨x,y⟩
    constructor
    · intro h
      obtain ⟨hxy,he⟩ := mem_filter.mp h
      obtain ⟨hx,hy⟩ := mem_product.mp hxy
      refine mem_biUnion.mpr ⟨_,hs x hx,mem_product.mpr ⟨?_,?_⟩⟩
      · exact mem_anchors.mpr ⟨(mem_Icc.mp hx).1,(mem_Icc.mp hx).2,rfl⟩
      · exact mem_anchors.mpr ⟨(mem_Icc.mp hy).1,(mem_Icc.mp hy).2,he.symm⟩
    · intro h
      obtain ⟨z,_,hz⟩ := mem_biUnion.mp h
      obtain ⟨hx,hy⟩ := mem_product.mp hz
      obtain ⟨xl,xu,he⟩ := mem_anchors.mp hx
      obtain ⟨yl,yu,he'⟩ := mem_anchors.mp hy
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨xl,xu⟩,mem_Icc.mpr ⟨yl,yu⟩⟩,
        he.trans he'.symm⟩
  rw [matchRate,eq,card_biUnion hd,Nat.cast_sum,sum_div]
  simp [F,A,B,frequency,count,pow_two,div_mul_div_comm]

/-- Uniform control of single-state errors is enough for a comparison
of independent samples, even when mass escapes to infinity. -/
theorem match_approx {f g : ℕ → ℕ} {N : ℕ} {p q : ℕ → ℝ} {A B δ L : ℝ}
    (hd : 0 ≤ δ) (hp : ∀ y, |frequency f N y - p y * A| ≤ δ)
    (hq : ∀ y, |frequency g N y - q y * B| ≤ δ)
    (hb : B ∈ Set.Icc (0:ℝ) 1) (h₀ : ∀ y, 0 ≤ q y)
    (hs : ∀ s : Finset ℕ, ∑ y ∈ s, q y ≤ 1)
    (hl : Tendsto (fun r => ∑ y ∈ range r, p y * q y) atTop (𝓝 L)) :
    |matchRate f g N - L * A * B| ≤ 2*δ := by
  have hv : ∀ᶠ r : ℕ in atTop, ∀ n ∈ Icc 1 N, f n ∈ range r :=
    (eventually_all_finset _).mpr fun n _ =>
      (eventually_gt_atTop (f n)).mono fun _ h => mem_range.mpr h
  apply le_of_tendsto (tendsto_const_nhds.sub ((hl.mul_const A).mul_const B)).abs
  filter_upwards [hv] with r hr
  rw [match_sum f g N (range r) hr, sum_mul, sum_mul, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ y ∈ range r, (frequency f N y * δ + δ * q y) := by
      apply sum_le_sum
      intro y _
      have ha : 0 ≤ frequency f N y := by unfold frequency; positivity
      rw [show frequency f N y * frequency g N y - p y * q y * A * B =
          frequency f N y * (frequency g N y - q y * B) +
          (frequency f N y - p y * A) * (q y * B) by ring]
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg (mul_nonneg (h₀ y) hb.1)]
      exact add_le_add (mul_le_mul_of_nonneg_left (hq y) ha)
        (mul_le_mul (hp y) (mul_le_of_le_one_right (h₀ y) hb.2)
          (mul_nonneg (h₀ y) hb.1) hd)
    _ ≤ 1 * δ + δ * 1 := by
      rw [sum_add_distrib, ← sum_mul, ← mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_right (frequency_sum f N _) hd)
        (mul_le_mul_of_nonneg_left (hs _) hd)
    _ = 2 * δ := by ring

end Collatz.Phase
