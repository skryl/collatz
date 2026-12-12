import Collatz.PhaseJointState
import Collatz.BiasPower

/-! # Occupation with the exact change of clock imposed

On a cycle, each prescribed remainder of the elapsed time after
the first hit determines two first-visit residues. Summing their
joint probabilities saves an arbitrary fixed factor.
-/

namespace Collatz.Phase

open Finset Filter Function Topology Clock Mean
open scoped Classical

private theorem lap_odd {d y : ℕ} (hh : shortcut^[d] y = y) (b r : ℕ) :
    oddInputs (d*b+r) y = b * oddInputs d y + oddInputs r y := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ, Nat.add_comm (d*b), Nat.add_assoc, oddInputs_add_steps, hh,
      ih, Nat.succ_mul]
    omega

private theorem clock_residues {n k l y d m : ℕ}
    (hh : shortcut^[d] y = y) (ha : 0 < d*m)
    (hy : shortcut^[k] n = y) (hl : k+oddInputs k n = l) :
    ∃ r ∈ range (d*m), ReachesShortcut y n ∧
      shortcutVisit y n ≡ k-r [MOD d*m] ∧
      oddVisit y n ≡ l-k-oddInputs r y [MOD m] := by
  obtain ⟨hp,hk⟩ := (shortcutVisit_le_iff y n k).mpr ⟨k,le_rfl,hy⟩
  let b := (k-shortcutVisit y n)/(d*m)
  let r := (k-shortcutVisit y n)%(d*m)
  have h₁ : k-shortcutVisit y n = d*m*b + r := (Nat.div_add_mod _ _).symm
  have h₂ : k-r = shortcutVisit y n + d*m*b := by omega
  refine ⟨r,mem_range.mpr (Nat.mod_lt _ ha),hp,?_,?_⟩
  · rw [h₂, Nat.ModEq]
    simp
  · rw [← hl, Nat.add_sub_cancel_left, Bias.split_at_hit hp k hk, h₁, Nat.mul_assoc,
      lap_odd hh, ← Nat.add_assoc, Nat.add_sub_cancel, Nat.mul_assoc m, Nat.ModEq]
    simp

private theorem clock_small {y d : ℕ} {h : ℝ}
    (hh : Cycle shortcut y d) (hp : HasDensity (ReachesShortcut y) h)
    (k l : ℕ → ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (count (fun n => shortcut^[k N] n = y ∧ k N+oddInputs (k N) n=l N) N : ℝ)/N < ε := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max 0 (h/ε))
  have hm' := Nat.cast_pos.mp (lt_of_le_of_lt (le_max_left _ _) hm)
  have ha := Nat.mul_pos hh.pos hm'
  have hab : 0 < ((d*m : ℕ) : ℝ) := Nat.cast_pos.mpr ha
  have ha' : h/(((d*m : ℕ) : ℝ)*m) < ε/(d*m : ℕ) := by
    rw [mul_comm, ← div_div, div_lt_div_iff_of_pos_right hab, div_lt_iff₀
      (Nat.cast_pos.mpr hm'), mul_comm]
    exact (div_lt_iff₀ he).mp (lt_of_le_of_lt (le_max_right _ _) hm)
  let P := fun N r n => ReachesShortcut y n ∧
      shortcutVisit y n ≡ k N-r [MOD d*m] ∧
      oddVisit y n ≡ l N-k N-oddInputs r y [MOD m]
  have hsmall : ∀ᶠ N : ℕ in atTop, ∀ r ∈ range (d*m),
      (count (P N r) N : ℝ)/N < ε/(d*m : ℕ) :=
    (eventually_all_finset _).mpr fun r _ =>
      (shortcut_joint hp ha hm' (fun N => k N-r)
        (fun N => l N-k N-oddInputs r y)).eventually_lt_const ha'
  filter_upwards [hsmall] with N hn
  have hcount : count (fun n => shortcut^[k N] n = y ∧ k N+oddInputs (k N) n=l N) N ≤
      ∑ r ∈ range (d*m), count (P N r) N := by
    refine le_trans (card_le_card ?_) (card_biUnion_le (s := range (d*m))
      (t := fun r => anchors (P N r) N))
    intro n hn
    obtain ⟨hl,hu,hy,he⟩ := mem_anchors.mp hn
    obtain ⟨r,hr,hpr⟩ := clock_residues hh.lap ha hy he
    exact mem_biUnion.mpr ⟨r,hr,mem_anchors.mpr ⟨hl,hu,hpr⟩⟩
  apply lt_of_le_of_lt (div_le_div_of_nonneg_right (Nat.cast_le.mpr hcount) (Nat.cast_nonneg N))
  rw [Nat.cast_sum, Finset.sum_div]
  apply lt_of_lt_of_eq (sum_lt_sum_of_nonempty (nonempty_range_iff.mpr ha.ne') hn)
  rw [sum_const, card_range, nsmul_eq_mul, mul_div_cancel₀ _ hab.ne']

theorem periodic_atom (y : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ k l : ℕ,
      (count (fun n => shortcut^[k] n = y ∧ k+oddInputs k n=l) N : ℝ)/N < ε := by
  by_cases hh : 0 < y ∧ y ∈ periodicPts shortcut
  · apply all_times
    intro k
    apply all_times
    intro l
    exact clock_small (Cycle.minimal hh.2) (shortcut_targets hh.1).choose_spec.2.1 k l he
  have hz : mass y = 0 := by
    by_cases hy : 0 < y
    · exact mass_eq_zero (fun hp => hh ⟨hy,hp⟩)
    simp [mass,hy]
  filter_upwards [state_uniform y he] with N hn k l
  have ht := hn k
  rw [hz,zero_mul,sub_zero] at ht
  refine lt_of_le_of_lt ?_ (abs_lt.mp ht).2
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (count_mono fun _ _ _ hw => hw.1)) (Nat.cast_nonneg N)

end Collatz.Phase
