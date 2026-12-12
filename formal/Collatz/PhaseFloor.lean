import Collatz.PhasePeriods

/-!
# A finite lower bound for the height of a second cycle

A balanced binary subdivision checks first drops for all positive
starts from two through 8193. Every comparison is kernel-evaluated.
The bound is used for the numerical contrast estimate, independently
of the much larger computational verifications in the literature.
-/

namespace Collatz.Phase

private def smallDrop (b x : ℕ) : ℕ → Bool
  | 0 => false
  | k+1 => x < b || smallDrop b (shortcut x) k

private def allDrop (b : ℕ) : ℕ → Bool
  | 0 => smallDrop b b 512
  | k+1 => allDrop b k && allDrop (b + 2^k) k

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private theorem small_verify : allDrop 2 13 = true := by
  decide +kernel

private theorem small_spec {k b x : ℕ} (h : smallDrop b x k = true) :
    ∃ i, shortcut^[i] x < b := by
  induction k generalizing x with
  | zero => simp [smallDrop] at h
  | succ k ih =>
    simp only [smallDrop, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with hl|hh
    · exact ⟨0,hl⟩
    obtain ⟨i,hi⟩ := ih hh
    exact ⟨i+1,hi⟩

private theorem all_spec {b k : ℕ} (h : allDrop b k = true) (x : ℕ) (hx : b ≤ x)
    (hu : x < b+2^k) : ∃ i, shortcut^[i] x < x := by
  induction k generalizing b with
  | zero =>
    rw [allDrop] at h
    have he : b = x := by simp only [pow_zero] at hu; omega
    exact he ▸ small_spec h
  | succ k ih =>
    rw [allDrop,Bool.and_eq_true] at h
    rw [pow_succ] at hu
    by_cases ht : x < b+2^k
    · exact ih h.1 hx ht
    exact ih h.2 (by omega) (by omega)

theorem reaches_small {n : ℕ} (hn : 0 < n) (hu : n < 8194) : Reaches n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases he : n = 1
    · exact he.symm ▸ reaches_one
    obtain ⟨i,hi⟩ := all_spec small_verify n (by omega) (by norm_num; omega)
    exact (reaches_shortcut_iterate i n).mp
      (ih _ hi (Bias.iter_pos hn i) (hi.trans hu))

end Collatz.Phase
