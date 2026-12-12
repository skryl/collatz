import Collatz.PhaseBasins
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# Grouping the collision coefficient by components

The square masses over one periodic component of density a and period d
sum to a²/d. The representative can be any point on that cycle.
-/

namespace Collatz.Phase

open Finset Filter Function Topology Mean Branch Clock

noncomputable def componentEnergy (p : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑' x : least ⁻¹' {m}, p ↑x ^ 2

theorem shortcut_component_sum : HasSum (componentEnergy mass) coefficient :=
  mass_square_summable.hasSum.tsum_fiberwise least

theorem ordinary_component_sum : HasSum (componentEnergy ordinaryMass) ordinaryCoefficient :=
  ordinary_mass_square_summable.hasSum.tsum_fiberwise least

variable {a : ℕ → ℝ}

private theorem periodic_energy (f : ℕ → ℕ) (p : ℕ → ℝ)
    (hb : ∀ {y}, y ∈ periodicPts f → ∀ x, (∃ i, f^[i] x = y) ↔ least x = least y)
    (hv : ∀ {y}, 0 < y → y ∈ periodicPts f → p y = a (least y) / minimalPeriod f y)
    (hz : ∀ {y}, y ∉ periodicPts f → p y = 0)
    {n : ℕ} (hn : 0 < n) (hp : n ∈ periodicPts f) :
    componentEnergy p (least n) = a (least n) ^ 2 / minimalPeriod f n := by
  let d := minimalPeriod f n
  let b := fun j : ℕ => f^[j] n
  let S := (range d).image b
  have hd : 0 < d := minimalPeriod_pos_of_mem_periodicPts hp
  have hc : S.card = d := by
    have hi : Set.InjOn b (range d : Set ℕ) :=
      fun _ h _ h' he => (Cycle.minimal hp).distinct (mem_range.mp h) (mem_range.mp h') he
    exact (card_image_of_injOn hi).trans (card_range d)
  let U := least ⁻¹' {least n}
  let g := U.indicator (fun x => p x ^ 2)
  have h₁ (x : ℕ) (hx : x ∉ S) : g x = 0 := by
    by_cases hu : x ∈ U
    · have ht : x ∉ periodicPts f := by
        intro h
        obtain ⟨j,hj⟩ := (hb h n).mpr (Eq.symm hu)
        exact hx (mem_image.mpr ⟨j%d,mem_range.mpr (Nat.mod_lt j hd),
          ((isPeriodicPt_minimalPeriod f n).iterate_mod_apply j).trans hj⟩)
      simp [g,Set.indicator_of_mem hu,hz ht]
    exact Set.indicator_of_notMem hu _
  have h₂ (x : ℕ) (hx : x ∈ S) : g x = (a (least n) / d)^2 := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    have ht : b j ∈ periodicPts f :=
      mk_mem_periodicPts hd ((isPeriodicPt_minimalPeriod f n).apply_iterate j)
    have hu : least (b j) = least n := ((hb ht n).mp ⟨j,rfl⟩).symm
    have hl : 0 < b j := lt_of_lt_of_le (least_pos hn) (hu ▸ least_le (b j))
    rw [show g (b j) = p (b j) ^ 2 from Set.indicator_of_mem (show b j ∈ U from hu) _,
      hv hl ht,hu,show minimalPeriod f (b j) = d from minimalPeriod_apply_iterate hp j]
  rw [componentEnergy,_root_.tsum_subtype U (fun x => p x ^ 2)]
  change (∑' x, g x) = a (least n) ^ 2 / d
  rw [tsum_eq_sum h₁,sum_congr rfl h₂,sum_const,hc,nsmul_eq_mul]
  field_simp

theorem shortcut_component (hd : ∀ m, HasDensity (Component m) (a m))
    {n : ℕ} (hn : 0 < n) (hp : n ∈ periodicPts shortcut) :
    componentEnergy mass (least n) = a (least n) ^ 2 / minimalPeriod shortcut n :=
  periodic_energy shortcut mass shortcut_basin (shortcut_atom_formula hd) mass_eq_zero hn hp

theorem ordinary_component (hd : ∀ m, HasDensity (Component m) (a m))
    {n : ℕ} (hn : 0 < n) (hp : n ∈ periodicPts collatz) :
    componentEnergy ordinaryMass (least n) = a (least n) ^ 2 / minimalPeriod collatz n :=
  periodic_energy collatz ordinaryMass ordinary_basin (ordinary_atom_formula hd)
    ordinary_mass_eq_zero hn hp

theorem component_vanish {m : ℕ}
    (hm : ¬ ∃ n, 0 < n ∧ least n = m ∧ n ∈ periodicPts shortcut) :
    componentEnergy mass m = 0 ∧ componentEnergy ordinaryMass m = 0 := by
  constructor
  · unfold componentEnergy
    refine (tsum_eq_sum (s := ∅) ?_).trans sum_empty
    rintro ⟨n,hn⟩ _
    by_cases h : 0 < n
    · simp [mass_eq_zero (fun hp => hm ⟨n,h,hn,hp⟩)]
    simp [mass,h]
  · unfold componentEnergy
    refine (tsum_eq_sum (s := ∅) ?_).trans sum_empty
    rintro ⟨n,hn⟩ _
    by_cases h : 0 < n
    · have hz : n ∉ periodicPts collatz := by
        intro hp
        obtain ⟨y,hy,he,hu⟩ := shortcut_representative h hp
        exact hm ⟨y,hy,he.trans hn,hu⟩
      simp [ordinary_mass_eq_zero hz]
    simp [ordinaryMass,h]

end Collatz.Phase
