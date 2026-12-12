import Collatz.PhasePositive
import Collatz.PhasePeriodic

/-!
# The total mass of the periodic components

The union at any finite target cutoff is invariant. Uniform convergence
of natural means lets us pass to the union over all cutoffs. An escaping
start would give positive lower density in the complement.
-/

namespace Collatz.Phase

open Filter Topology Clock Mean Function Finset
open scoped Classical

def Ends (n : ℕ) : Prop :=
  ∃ i : ℕ, shortcut^[i] n ∈ periodicPts shortcut

def Near (B n : ℕ) : Prop :=
  ∃ y : ℕ, 0 < y ∧ y ≤ B ∧ y ∈ periodicPts shortcut ∧ ReachesShortcut y n

private theorem ends_step (n : ℕ) : Ends (shortcut n) ↔ Ends n := by
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨i+1,hi⟩
  · rintro ⟨i,hi⟩
    refine ⟨i,?_⟩
    rw [← iterate_succ_apply, iterate_succ_apply']
    exact mk_mem_periodicPts (minimalPeriod_pos_of_mem_periodicPts hi)
      (isPeriodicPt_minimalPeriod shortcut (shortcut^[i] n)).apply

private theorem ends_iter (n i : ℕ) : Ends (shortcut^[i] n) ↔ Ends n := by
  induction i with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply', ends_step, ih]

private theorem near_step (B n : ℕ) : Near B (shortcut n) ↔ Near B n := by
  constructor
  · rintro ⟨y,hy,hB,hp,i,hi⟩
    exact ⟨y,hy,hB,hp,i+1,hi⟩
  · rintro ⟨y,hy,hB,hp,h⟩
    refine ⟨y,hy,hB,hp,?_⟩
    by_cases hn : n = y
    · subst n
      let d := minimalPeriod shortcut y
      have hd : 0 < d := minimalPeriod_pos_of_mem_periodicPts hp
      refine ⟨d-1,?_⟩
      rw [← iterate_succ_apply, show (d-1).succ = d by omega]
      exact isPeriodicPt_minimalPeriod shortcut y
    exact (reachesShortcut_step y n hn).mp h

private theorem near_ends {B n : ℕ} (hn : Near B n) : Ends n := by
  obtain ⟨y,_,_,hp,i,hi⟩ := hn
  exact ⟨i,hi.symm ▸ hp⟩

theorem end_mass : ∃ p : ℝ, HasDensity Ends p ∧ ∃ v : ℕ → ℝ,
    (∀ B, HasDensity (Near B) (v B)) ∧ Tendsto v atTop (𝓝 p) := by
  obtain ⟨p,_,hp⟩ := density Ends 0 (fun n _ => ends_step n)
  have h (B : ℕ) := density (Near B) 0 (fun n _ => near_step B n)
  choose v hv using h
  refine ⟨p,hp,v,fun B => (hv B).2, Metric.tendsto_nhds.mpr ?_⟩
  intro ε he
  obtain ⟨N,hN⟩ := uniform_density 0 (ε/3) (by positivity)
  have hj (n : ℕ) : ∃ y : ℕ, 0 < n → Ends n →
      0 < y ∧ y ∈ periodicPts shortcut ∧ ReachesShortcut y n := by
    by_cases h : Ends n
    · obtain ⟨i,hi⟩ := h
      exact ⟨_,fun hn _ => ⟨Bias.iter_pos hn i,hi,i,rfl⟩⟩
    exact ⟨0,fun _ he => (h he).elim⟩
  choose y hy using hj
  filter_upwards [eventually_ge_atTop (∑ n ∈ Icc 1 N, y n)] with B hB
  have hc : count (Near B) N = count Ends N := by
    refine le_antisymm (count_mono (fun _ _ _ => near_ends)) (count_mono ?_)
    intro n hn hu he'
    have hb := (single_le_sum (f := y) (fun _ _ => Nat.zero_le _)
      (mem_Icc.mpr ⟨hn,hu⟩)).trans hB
    exact ⟨_,(hy n hn he').1,hb,(hy n hn he').2⟩
  have h₁ := hN N le_rfl Ends (fun n _ => ends_step n) p hp
  have h₂ := hN N le_rfl (Near B) (fun n _ => near_step B n) (v B) (hv B).2
  rw [hc,abs_le] at h₂
  rw [abs_le] at h₁
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private theorem escape_target (n : ℕ) (hn : 0 < n) (he : ¬ Ends n) :
    ∃ y : ℕ, y % 3 = 2 ∧ ¬ Ends y := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hh : ¬ Ends (shortcut n) := fun h => he ((ends_step n).mp h)
    rcases Nat.mod_two_eq_zero_or_one n with h|h
    · have hs : shortcut n = n/2 := by simp [shortcut, h]
      exact ih (shortcut n) (by omega) (shortcut_pos hn) hh
    refine ⟨shortcut n, ?_, hh⟩
    simp [shortcut,h]
    omega

theorem ends_iff {p : ℝ} (hp : HasDensity Ends p) :
    p = 1 ↔ ∀ n : ℕ, 0 < n → Ends n := by
  constructor
  · intro he n hn
    by_contra hh
    obtain ⟨y,hy,hu⟩ := escape_target n hn hh
    have ht : PositiveLowerDensity (fun n => ¬ Ends n) := by
      apply density_mono (target_positive_density (t := y) (by omega))
      intro v hv h
      obtain ⟨i,hi⟩ := (reachesTarget_iff_shortcut y v (by omega)).mp hv
      exact hu (hi ▸ (ends_iter v i).mpr h)
    have := hp.compl.pos ht
    linarith
  · intro h
    have hz : HasDensity (fun n => ¬ Ends n) 0 := by
      apply tendsto_const_nhds.congr'
      apply Eventually.of_forall
      intro X
      have hu : anchors (fun n => ¬ Ends n) X = ∅ := by
        apply eq_empty_of_forall_notMem
        intro n hn
        obtain ⟨ha,_,hb⟩ := mem_anchors.mp hn
        exact hb (h n ha)
      simp only [count,hu,card_empty,Nat.cast_zero,zero_div]
    have := tendsto_nhds_unique hp.compl hz
    linarith

end Collatz.Phase
