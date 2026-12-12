import Collatz.PhaseLate
import Collatz.PhaseGated

/-!
# Residues among visitors meeting the deadline on the same clock
-/

namespace Collatz.Phase

open Finset Filter Topology Clock Mean

def DeadlineUniform (P : ℕ → Prop) (c : ℕ → ℕ) : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ j L : ℕ → ℕ, ∀ {h : ℝ},
    Tendsto (fun N => (count (fun n => P n ∧ c n ≤ L N) N : ℝ)/N) atTop (𝓝 h) →
    Tendsto (fun N => (count (fun n => P n ∧ c n ≡ j N [MOD d] ∧ c n ≤ L N) N : ℝ)/N)
      atTop (𝓝 (h/d))

theorem shortcut_deadline (t : ℕ) : DeadlineUniform (ReachesShortcut t) (shortcutVisit t) := by
  intro d hd j L h hh
  simpa only [Nat.ModEq, Nat.mod_one, true_and, and_true, Nat.cast_one, mul_one,
    and_assoc, and_left_comm, and_comm] using
    shortcut_timed_joint t L hh hd (show 0 < 1 by decide) j (fun _ => 0)

theorem odd_deadline (t : ℕ) : DeadlineUniform (ReachesShortcut t) (oddVisit t) := by
  intro d hd j L h hh
  simpa only [Nat.ModEq, Nat.mod_one, true_and, and_true, Nat.cast_one, one_mul,
    and_assoc, and_left_comm, and_comm] using
    odd_timed_joint t L hh (show 0 < 1 by decide) hd (fun _ => 0) j

theorem ordinary_deadline (t : ℕ) : DeadlineUniform (ReachesTarget t) (visit t) := by
  intro d hd j L h hh
  have ht := tendsto_finsetSum (range d) (fun i _ =>
    ordinary_timed_joint t L hh hd hd (fun N => j N+d-i) (fun _ => i))
  have heq (N : ℕ) :=
    split_sum (fun n => ReachesTarget t n ∧ visit t n ≤ L N)
      (evenDepartures t) (oddDepartures t) hd N (j N)
  simp only [← Finset.sum_div, heq, departures_sum, sum_const, card_range, nsmul_eq_mul] at ht
  have he : (d : ℝ) * h / (d*d) = h/d := by
    have hp : 0 < (d : ℝ) := by exact_mod_cast hd
    field_simp
  rw [he] at ht
  simpa only [and_assoc, and_left_comm, and_comm] using ht

end Collatz.Phase
