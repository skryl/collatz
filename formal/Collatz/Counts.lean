import Collatz.Orbit
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Positive integer anchors

A sample of size X uses precisely 1 through X. A window may extend beyond X.
The counts in this file do not assume decidability of convergence.
-/

namespace Collatz

open Finset
open scoped Classical

noncomputable def anchors (P : ℕ → Prop) (X : ℕ) : Finset ℕ :=
  (Icc 1 X).filter P

@[simp] theorem mem_anchors {P : ℕ → Prop} {X n : ℕ} :
    n ∈ anchors P X ↔ 1 ≤ n ∧ n ≤ X ∧ P n := by
  simp [anchors, and_assoc]

noncomputable def count (P : ℕ → Prop) (X : ℕ) : ℕ :=
  (anchors P X).card

theorem count_mono {P Q : ℕ → Prop} {X : ℕ}
    (h : ∀ n, 1 ≤ n → n ≤ X → P n → Q n) : count P X ≤ count Q X := by
  apply card_le_card
  intro n hn
  obtain ⟨hl, hu, hp⟩ := mem_anchors.mp hn
  exact mem_anchors.mpr ⟨hl, hu, h n hl hu hp⟩

theorem count_le (P : ℕ → Prop) (X : ℕ) : count P X ≤ X := by
  simpa [count] using (show (anchors P X).card ≤ (Icc 1 X).card from
    card_le_card (filter_subset _ _))

theorem count_or_le (P Q : ℕ → Prop) (X : ℕ) :
    count (fun n => P n ∨ Q n) X ≤ count P X + count Q X := by
  refine le_trans (card_le_card ?_) (card_union_le (anchors P X) (anchors Q X))
  intro n hn
  obtain ⟨hl, hu, hp | hq⟩ := mem_anchors.mp hn
  · exact mem_union_left _ (mem_anchors.mpr ⟨hl, hu, hp⟩)
  · exact mem_union_right _ (mem_anchors.mpr ⟨hl, hu, hq⟩)

/-- An entirely integral formulation of positive lower density. -/
def PositiveLowerDensity (P : ℕ → Prop) : Prop :=
  ∃ d X₀ : ℕ, 0 < d ∧ ∀ X ≥ X₀, X ≤ d * count P X

theorem density_of_floor {P : ℕ → Prop} {c : ℝ} (hc : 0 < c)
    (h : ∀ X : ℕ, ⌊c * X⌋₊ ≤ count P X) : PositiveLowerDensity P := by
  obtain ⟨d, hd⟩ := exists_nat_gt (2 / c)
  have hd' : 2 < (d : ℝ) * c := (div_lt_iff₀ hc).mp hd
  have hdpos : 0 < d := by
    by_contra! hn
    have : d = 0 := by omega
    norm_num [this] at hd'
  refine ⟨d, d, hdpos, ?_⟩
  intro X hX
  have hlow : c * X < (count P X : ℝ) + 1 :=
    (Nat.lt_floor_add_one (c * X)).trans_le (by exact_mod_cast Nat.add_le_add_right (h X) 1)
  have h1 := mul_le_mul_of_nonneg_right hd'.le (Nat.cast_nonneg (α := ℝ) X)
  have h2 := mul_le_mul_of_nonneg_left hlow.le (Nat.cast_nonneg (α := ℝ) d)
  have h3 : (d : ℝ) ≤ X := by exact_mod_cast hX
  rw [mul_assoc] at h1
  rw [mul_add, mul_one] at h2
  have h4 : (X : ℝ) ≤ d * (count P X : ℝ) := by linarith only [h1, h2, h3]
  exact_mod_cast h4

/-- Each member of the half-open block [n, n+D) fails. -/
def Misses (D n : ℕ) : Prop := ∀ i < D, Fails (n + i)

theorem misses_mono {D E n : ℕ} (h : D ≤ E) (hm : Misses E n) : Misses D n :=
  fun i hi => hm i (lt_of_lt_of_le hi h)

/-- Every member of the interval [n, n+D) lies outside P. -/
def Avoids (P : ℕ → Prop) (D n : ℕ) : Prop := ∀ i < D, ¬ P (n + i)

end Collatz
