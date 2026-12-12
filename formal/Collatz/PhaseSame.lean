import Collatz.PhaseOrdinaryEnergy
import Collatz.PhaseState

/-! # Equal positions along the two clocks for one start -/

namespace Collatz.Phase

open Function Filter Topology Clock

/-- Away from the exact time change, a common value is already periodic. -/
theorem misaligned_periodic {n k l : ℕ} (hk : k + oddInputs k n ≠ l)
    (he : shortcut^[k] n = collatz^[l] n) : shortcut^[k] n ∈ periodicPts collatz := by
  have hh := Deadline.exact_time k n
  rcases lt_or_gt_of_ne hk with h | h
  · refine mk_mem_periodicPts (Nat.sub_pos_of_lt h) ?_
    change collatz^[l - (k + oddInputs k n)] (shortcut^[k] n) = _
    rw [← hh, ← iterate_add_apply, Nat.sub_add_cancel h.le, hh, he]
  · refine mk_mem_periodicPts (Nat.sub_pos_of_lt h) ?_
    change collatz^[k + oddInputs k n - l] (shortcut^[k] n) = _
    rw [he, ← iterate_add_apply, Nat.sub_add_cancel h.le, hh, he]

theorem unaligned_periodic {n k l : ℕ} (hk : l < k ∨ 2*k < l)
    (he : shortcut^[k] n = collatz^[l] n) : shortcut^[k] n ∈ periodicPts collatz := by
  apply misaligned_periodic _ he
  have := Clock.count_le k n
  omega

theorem same_limit (k l : ℕ → ℕ)
    (hk : Tendsto (cutoff 1 0 k) atTop atTop)
    (hl : Tendsto (cutoff 1 1 l) atTop atTop) :
    Tendsto (fun N => min (admitted N (k N)) (ordinaryAdmitted N (l N))) atTop (𝓝 1) := by
  have ht := (gaussian_curve
    (amplitude_pos (a:=1) (b:=0) (by norm_num) (by norm_num) (by norm_num)).ne').top.comp hk
  have hu := (gaussian_curve
    (amplitude_pos (a:=1) (b:=1) (by norm_num) (by norm_num) (by norm_num)).ne').top.comp hl
  have h := ht.min hu
  rw [min_self] at h
  exact h

end Collatz.Phase
