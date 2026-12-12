import Collatz.PhaseBasins

/-!
# Tightness of all periodic targets visited by the sample
-/

namespace Collatz.Phase

open Filter Function Mean Branch Finset

private theorem bounded_cycle (x : ℕ) :
    ∃ M, ∀ y ∈ periodicPts collatz, ReachesTarget y x → y ≤ M := by
  by_cases h : ∃ z ∈ periodicPts collatz, ReachesTarget z x
  · obtain ⟨z,hz,ht⟩ := h
    let d := minimalPeriod collatz z
    have hd : 0 < d := minimalPeriod_pos_of_mem_periodicPts hz
    refine ⟨∑ i ∈ range d, collatz^[i] z,?_⟩
    intro y hy hx
    obtain ⟨k,hk⟩ := (ordinary_basin hy z).mpr
      (((ordinary_basin hz x).mp ht).symm.trans ((ordinary_basin hy x).mp hx))
    rw [← hk,← (isPeriodicPt_minimalPeriod collatz z).iterate_mod_apply k]
    exact single_le_sum (f := fun i => collatz^[i] z) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr (Nat.mod_lt _ hd))
  exact ⟨0,fun y hy ht => (h ⟨y,hy,ht⟩).elim⟩

theorem periodic_tail {ε : ℝ} (he : 0 < ε) :
    ∃ B : ℕ, ∀ᶠ N : ℕ in atTop,
      (count (fun n => ∃ y ≥ B, y ∈ periodicPts collatz ∧ ReachesTarget y n) N : ℝ)/N < ε := by
  obtain ⟨N,hN⟩ := uniform_density 0 (ε/3) (by positivity)
  choose M hM using bounded_cycle
  let B := (∑ n ∈ Icc 1 N, M n) + 1
  let P := fun n => ∃ y ≥ B, y ∈ periodicPts collatz ∧ ReachesTarget y n
  have hu (n : ℕ) (_ : 0 ≤ n) : P (shortcut n) ↔ P n := by
    constructor
    · rintro ⟨y,hy,hp,h⟩
      exact ⟨y,hy,hp,(ordinary_basin hp n).mpr
        ((least_shortcut n).symm.trans ((ordinary_basin hp _).mp h))⟩
    rintro ⟨y,hy,hp,h⟩
    exact ⟨y,hy,hp,(ordinary_basin hp _).mpr
      ((least_shortcut n).trans ((ordinary_basin hp n).mp h))⟩
  have hz : anchors P N = ∅ := by
    apply eq_empty_of_forall_notMem
    intro n hn
    obtain ⟨ha,hb,y,hy,hp,ht⟩ := mem_anchors.mp hn
    have hm : M n < B := Nat.lt_succ_of_le (single_le_sum
      (f := M) (fun _ _ => Nat.zero_le _) (mem_Icc.mpr ⟨ha,hb⟩))
    exact (hm.trans_le hy).not_ge (hM n y hp ht)
  obtain ⟨p,_,hp⟩ := density P 0 hu
  have h := hN N le_rfl P hu p hp
  rw [count,hz,card_empty,Nat.cast_zero,zero_div,abs_le] at h
  refine ⟨B,?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  have hh := hN n hn P hu p hp
  rw [abs_le] at hh
  change (count P n : ℝ)/n < ε
  linarith

end Collatz.Phase
