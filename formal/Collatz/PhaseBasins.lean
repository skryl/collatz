import Collatz.PhasePeriods
import Collatz.PhaseOrdinaryMass
import Collatz.PhaseEscape
import Collatz.BranchComponents

/-!
# Comparing periodic basins on the two maps

Every positive ordinary cycle has a shortcut representative. A periodic
target on either map is visited by exactly the members of its component.
This includes even shortcut targets that an ordinary trajectory may skip
when a shortcut combines two steps.
-/

namespace Collatz.Phase

open Finset Filter Function Topology Mean Branch Clock

theorem ordinary_basin {y : ℕ} (hp : y ∈ periodicPts collatz) (x : ℕ) :
    ReachesTarget y x ↔ least x = least y := by
  constructor
  · rintro ⟨i,hi⟩
    rw [← hi,least_iter]
  intro h
  obtain ⟨i,j,he⟩ := join_iff.mpr h
  let d := minimalPeriod collatz y
  have hd : 0 < d := minimalPeriod_pos_of_mem_periodicPts hp
  have hl := Nat.le_mul_of_pos_left j hd
  refine ⟨d*j-j+i,?_⟩
  rw [iterate_add_apply,he,← iterate_add_apply,Nat.sub_add_cancel hl]
  exact (isPeriodicPt_minimalPeriod collatz y).mul_const j

theorem shortcut_basin {y : ℕ} (hp : y ∈ periodicPts shortcut) (x : ℕ) :
    ReachesShortcut y x ↔ least x = least y := by
  have hs (n : ℕ) : ReachesShortcut y (shortcut n) ↔ ReachesShortcut y n := by
    by_cases he : n = y
    · subst n
      have hd := minimalPeriod_pos_of_mem_periodicPts hp
      refine iff_of_true ⟨minimalPeriod shortcut y - 1,?_⟩ ⟨0,rfl⟩
      rw [← iterate_succ_apply,show (minimalPeriod shortcut y - 1).succ = minimalPeriod shortcut y by omega]
      exact isPeriodicPt_minimalPeriod shortcut y
    exact (reachesShortcut_step _ _ he).symm
  have ho (n : ℕ) : ReachesShortcut y (collatz n) ↔ ReachesShortcut y n := by
    by_cases hn : n % 2 = 0
    · rw [show collatz n = shortcut n by simp [collatz,shortcut,hn],hs]
    have he : shortcut (collatz n) = shortcut n := by
      simp [shortcut,collatz,hn]
      omega
    rw [← hs (collatz n),he,hs]
  have hi (n i : ℕ) : ReachesShortcut y (collatz^[i] n) ↔ ReachesShortcut y n := by
    induction i with
    | zero => rfl
    | succ i ih => rw [iterate_succ_apply',ho,ih]
  constructor
  · rintro ⟨i,hi⟩
    exact join_iff.mp ⟨_,0,(Deadline.exact_time i x).trans hi⟩
  intro h
  obtain ⟨i,j,he⟩ := join_iff.mpr h
  rw [← hi x i,he,hi]
  exact ⟨0,rfl⟩

theorem shortcut_representative {n : ℕ} (hn : 0 < n) (hp : n ∈ periodicPts collatz) :
    ∃ y, 0 < y ∧ least y = least n ∧ y ∈ periodicPts shortcut := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases he : n%2 = 0
    · have hd := minimalPeriod_pos_of_mem_periodicPts hp
      have ha : collatz n ∈ periodicPts collatz :=
        mk_mem_periodicPts hd (isPeriodicPt_minimalPeriod collatz n).apply
      have ht : collatz n = n/2 := by simp [collatz,he]
      obtain ⟨y,hy,hl,hu⟩ := ih (collatz n) (by omega) (by omega) ha
      exact ⟨y,hy,hl.trans (least_step n),hu⟩
    have hh := (ordinary_basin hp _).mpr (least_shortcut n)
    obtain ⟨k,hk⟩ := (reachesTarget_iff_shortcut n _ (by omega)).mp hh
    exact ⟨n,hn,rfl,mk_mem_periodicPts (Nat.succ_pos k) hk⟩

variable {a : ℕ → ℝ}

theorem ordinary_atom_formula (hd : ∀ m, HasDensity (Component m) (a m))
    {y : ℕ} (hy : 0 < y) (hp : y ∈ periodicPts collatz) :
    ordinaryMass y = a (least y) / minimalPeriod collatz y := by
  have h := hd (least y)
  rw [← show ReachesTarget y = Component (least y) from funext fun n =>
    propext (ordinary_basin hp n)] at h
  rw [ordinaryMass,ite_eq_left hy,tendsto_nhds_unique (target_density y).choose_spec.2 h]

theorem shortcut_atom_formula (hd : ∀ m, HasDensity (Component m) (a m))
    {y : ℕ} (hy : 0 < y) (hp : y ∈ periodicPts shortcut) :
    mass y = a (least y) / minimalPeriod shortcut y := by
  have h := hd (least y)
  rw [← show ReachesShortcut y = Component (least y) from funext fun n =>
    propext (shortcut_basin hp n)] at h
  rw [mass,dite_eq_left hy,tendsto_nhds_unique (shortcut_targets hy).choose_spec.2.1 h]

end Collatz.Phase
