import Collatz.PhaseMoving
import Collatz.PhasePeriodic
import Collatz.PhaseLate

/-!
# No moving atom at infinity

The starting interval, observation time and target may all vary.
For a target tending to infinity, its current occupation tends to
zero in either map. This concerns the largest single atoms, not the
total mass above a large cutoff.
-/

namespace Collatz.Phase

open Finset Filter Topology Clock Mean Bias Function

/-- No prescribed time carries macroscopic mass of first arrivals,
even when the target also varies arbitrarily. -/
theorem Moving.no_atom {P : ℕ → ℕ → Prop} {c : ℕ → ℕ → ℕ} (hm : Moving P c)
    (t k : ℕ → ℕ) : Rare (fun N n => P (t N) n ∧ c (t N) n = k N) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨d,hd⟩ := exists_nat_gt (1/(ε/2))
  have hp : (0:ℝ) < d := lt_trans (by positivity) hd
  have hu : 1/(d:ℝ) < ε/2 := by
    rw [div_lt_iff₀ hp,mul_comm,← div_lt_iff₀ (half_pos hε)]
    exact hd
  filter_upwards [(hm (Nat.cast_pos.mp hp) t k).eventually_lt_const (half_pos hε),
    eventually_ge_atTop (1:ℕ)] with N hn hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  have hv := (div_le_one (Nat.cast_pos (α := ℝ) |>.mpr hN)).mpr
    (Nat.cast_le.mpr (Collatz.count_le (P (t N)) N))
  have ht := (div_le_div_of_nonneg_right hv hp.le).trans hu.le
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right (Nat.cast_le.mpr (count_mono
    (Q := fun n => P (t N) n ∧ c (t N) n ≡ k N [MOD d])
    fun _ _ _ h => ⟨h.1,by rw [h.2]⟩)) (Nat.cast_nonneg N)) ?_
  linarith only [ht,hn]

theorem shortcut_diffuse {t : ℕ → ℕ} (ht : Tendsto t atTop atTop) (k : ℕ → ℕ) :
    Rare (fun N n => shortcut^[k N] n = t N) := by
  refine ((shortcut_large_periodic ht).union (Moving.no_atom moving_shortcut t k)).sub ?_
  filter_upwards with N n _ _ h
  obtain ⟨hp,hu⟩ := (shortcutVisit_le_iff (t N) n (k N)).mpr ⟨k N,le_rfl,h⟩
  by_cases he : t N ∈ periodicPts shortcut
  · exact Or.inl ⟨he,hp⟩
  · exact Or.inr ⟨hp,unique_hit he (shortcutVisit_spec hp) h hu⟩

theorem ordinary_diffuse {t : ℕ → ℕ} (ht : Tendsto t atTop atTop) (k : ℕ → ℕ) :
    Rare (fun N n => collatz^[k N] n = t N) := by
  refine ((ordinary_large_periodic ht).union (Moving.no_atom moving_ordinary t k)).sub ?_
  filter_upwards with N n _ _ h
  obtain ⟨hp,hu⟩ := (visit_le_iff (t N) n (k N)).mpr ⟨k N,le_rfl,h⟩
  by_cases he : t N ∈ periodicPts collatz
  · exact Or.inl ⟨he,hp⟩
  · exact Or.inr ⟨hp,unique_hit he (visit_spec hp) h hu⟩

end Collatz.Phase
