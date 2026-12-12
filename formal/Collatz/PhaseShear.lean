import Collatz.PhaseGated
import Collatz.PhaseTogether

/-!
# Joint clock residues before either first-visit deadline

When the marked target is never skipped by a shortcut step, the ordinary
clock is exactly the sum of the shortcut clock and the odd count.
-/

namespace Collatz.Phase

open Finset Filter Topology Clock Mean

theorem TimedJoint.shear {P : ℕ → Prop} {c w u : ℕ → ℕ} (hj : TimedJoint P c w u) :
    TimedJoint P c (fun n => c n + w n) u := by
  intro L h hh d e hd he j k
  have ht := tendsto_finsetSum (range e) (fun i _ =>
    hj L hh (Nat.mul_pos hd he) he (fun N => j N%d+d*i) (fun N => k N+e-(j N%d+d*i)%e))
  have heq (N : ℕ) := shear_sum (fun n => P n ∧ u n ≤ L N) c w hd he N (j N) (k N)
  simp only [← Finset.sum_div, heq, sum_const, card_range, nsmul_eq_mul, Nat.cast_mul] at ht
  have hq : (e : ℝ) * h / (d*e*e) = h/(d*e) := by
    have hp : 0 < (d : ℝ) := by exact_mod_cast hd
    have he' : 0 < (e : ℝ) := by exact_mod_cast he
    field_simp
  rwa [hq] at ht

theorem timed_visits_shortcut {t : ℕ} (ht : t%6 ≠ 4) :
    TimedJoint (ReachesTarget t) (shortcutVisit t) (visit t) (shortcutVisit t) := by
  have he : ReachesTarget t = ReachesShortcut t :=
    funext (fun n => propext (reachesTarget_iff_shortcut t n ht))
  have hv : visit t = fun n => shortcutVisit t n + oddVisit t n :=
    funext (fun n => visit_eq_shortcut_add_odd t n ht)
  rw [he, hv]
  exact TimedJoint.shear (shortcut_timed_joint t)

theorem timed_visits_ordinary {t : ℕ} (ht : t%6 ≠ 4) :
    TimedJoint (ReachesTarget t) (shortcutVisit t) (visit t) (visit t) := by
  obtain ⟨_,_,hp⟩ := target_density t
  have he : ReachesTarget t = ReachesShortcut t :=
    funext (fun n => propext (reachesTarget_iff_shortcut t n ht))
  have hv : visit t = fun n => shortcutVisit t n + oddVisit t n :=
    funext (fun n => visit_eq_shortcut_add_odd t n ht)
  have hh : TimedJoint (ReachesTarget t) (shortcutVisit t) (oddVisit t) (visit t) := by
    refine timed_of_steps (ordinary_uniform hp) _ _ (t+1) 1 1
      (fun n hn => reachesTarget_step _ _ hn) ?_ ?_
      (fun n hn => by simpa [add_assoc] using visit_step t n hn)
    · intro n hn hs
      rw [he] at hs
      exact shortcutVisit_step _ _ hn hs
    · intro n hn hs
      rw [he] at hs
      exact oddVisit_step _ _ hn hs
  have h := TimedJoint.shear hh
  rwa [← hv] at h

end Collatz.Phase
