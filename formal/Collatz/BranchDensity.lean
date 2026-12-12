import Collatz.Branch
import Collatz.MeanApplication
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Finite disjoint unions and their limiting densities
-/

namespace Collatz.Branch

open Collatz.Mean Finset Filter Topology
open scoped Classical

theorem density_mono {P Q : ℕ → Prop} {a b : ℝ} (hp : HasDensity P a) (hq : HasDensity Q b)
    (h : ∀ n, 0 < n → P n → Q n) : a ≤ b := by
  apply le_of_tendsto_of_tendsto' hp hq
  intro X
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (count_mono fun n hn _ => h n hn)) (Nat.cast_nonneg _)

theorem density_cover {P Q S : ℕ → Prop} {a b c : ℝ}
    (hp : HasDensity P a) (hq : HasDensity Q b) (hs : HasDensity S c)
    (h : ∀ n, 0 < n → P n → Q n ∨ S n) : a ≤ b + c := by
  apply le_of_tendsto_of_tendsto' hp (Tendsto.add hq hs)
  intro X
  rw [← add_div, ← Nat.cast_add]
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr ((count_mono fun n hn _ => h n hn).trans (count_or_le Q S X)))
    (Nat.cast_nonneg _)

def UnionOf (P : ℕ → ℕ → Prop) (s : Finset ℕ) (n : ℕ) : Prop :=
  ∃ j ∈ s, P j n

theorem density_or {P Q : ℕ → Prop} {a b : ℝ}
    (hp : HasDensity P a) (hq : HasDensity Q b) (h : ∀ n, P n → Q n → False) :
    HasDensity (fun n => P n ∨ Q n) (a+b) := by
  apply (Tendsto.add hp hq).congr
  intro X
  have he : anchors (fun n => P n ∨ Q n) X = anchors P X ∪ anchors Q X := by
    ext n
    simp only [mem_anchors,mem_union]
    tauto
  have hd : Disjoint (anchors P X) (anchors Q X) := by
    exact disjoint_left.mpr fun n hn hm =>
      h n (mem_anchors.mp hn).2.2 (mem_anchors.mp hm).2.2
  simp only [count, he, card_union_of_disjoint hd, Nat.cast_add, add_div]

theorem density_union {P : ℕ → ℕ → Prop} {a : ℕ → ℝ}
    (hp : ∀ j, HasDensity (P j) (a j))
    (hd : ∀ j l n, P j n → P l n → j = l) (s : Finset ℕ) :
    HasDensity (UnionOf P s) (∑ j ∈ s, a j) := by
  induction s using Finset.induction_on with
  | empty =>
    have he (X : ℕ) : anchors (UnionOf P ∅) X = ∅ := by ext; simp [UnionOf]
    simp only [HasDensity, count, he, card_empty, Nat.cast_zero, zero_div, sum_empty]
    exact tendsto_const_nhds
  | @insert j s hj ih =>
    rw [sum_insert hj, show UnionOf P (insert j s) = fun n => P j n ∨ UnionOf P s n by
      ext n; simp [UnionOf]]
    apply density_or (hp j) ih
    rintro n h ⟨l,hl,hm⟩
    exact hj ((hd j l n h hm).symm ▸ hl)

theorem sum_of_cover {P : ℕ → ℕ → Prop} {a : ℕ → ℝ} {Q : ℕ → Prop} {b : ℝ}
    (hp : ∀ j, HasDensity (P j) (a j))
    (hd : ∀ j l n, P j n → P l n → j = l)
    (hq : HasDensity Q b)
    (hs : ∀ j n, P j n → Q n)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ s : Finset ℕ, b < (∑ j ∈ s, a j) + ε) :
    HasSum a b := by
  change Tendsto (fun s : Finset ℕ => ∑ j ∈ s, a j) atTop (𝓝 b)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨s,h⟩ := hc ε hε
  filter_upwards [eventually_ge_atTop s] with t ht
  have hlu := density_mono (density_union hp hd s) (density_union hp hd t)
    (fun _ _ ⟨j,hj,hm⟩ => ⟨j,ht hj,hm⟩)
  have hub := density_mono (density_union hp hd t) hq
    (fun n _ ⟨j,_,hm⟩ => hs j n hm)
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

end Collatz.Branch
