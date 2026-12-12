import Collatz.PhaseCap
import Collatz.BiasPower
import Collatz.Deadline

/-!
# Comparing ordinary and shortcut periods

The shortcut period counts all states of the ordinary cycle except
those bypassed at odd inputs. A positive cycle beyond the principal
one has at least five odd inputs for every eight shortcut steps.
-/

namespace Collatz.Phase

open Function Finset

private theorem lift_lap {n d : ℕ} (hp : IsPeriodicPt shortcut d n) :
    IsPeriodicPt collatz (d + oddInputs d n) n :=
  (Deadline.exact_time d n).trans hp

/-- Expanding one shortcut cycle gives exactly one ordinary cycle. -/
theorem period_eq {n : ℕ} (hn : 0 < n) (hp : n ∈ periodicPts shortcut) :
    minimalPeriod collatz n = minimalPeriod shortcut n +
      oddInputs (minimalPeriod shortcut n) n := by
  let d := minimalPeriod shortcut n
  let D := minimalPeriod collatz n
  have hc : Cycle shortcut n d := Cycle.minimal hp
  have hl := lift_lap hc.lap
  have hd : 0 < d := hc.pos
  have ho : 0 < D := minimalPeriod_pos_of_mem_periodicPts
    (mk_mem_periodicPts (Nat.add_pos_left hd _) hl)
  have h₁ : d ≤ D := by
    let f (i : ℕ) := (i + oddInputs i n) % D
    have hi : Set.InjOn f (range d : Set ℕ) := by
      intro i h j h' he
      apply hc.distinct (mem_range.mp h) (mem_range.mp h')
      have hw (r : ℕ) : collatz^[f r] n = shortcut^[r] n :=
        ((isPeriodicPt_minimalPeriod collatz n).iterate_mod_apply _).trans
          (Deadline.exact_time r n)
      exact (hw i).symm.trans ((congrArg (fun r => collatz^[r] n) he).trans (hw j))
    have hs : (range d).image f ⊆ range D := by
      intro y hy
      obtain ⟨r,_,rfl⟩ := mem_image.mp hy
      exact mem_range.mpr (Nat.mod_lt _ ho)
    simpa only [card_image_of_injOn hi,card_range] using card_le_card hs
  have h₂ := Deadline.odd_cost (i := d) hn (le_of_eq hc.lap)
  have h₃ : D ∣ d + oddInputs d n := hl.minimalPeriod_dvd
  have h₄ : D ≤ d + oddInputs d n := Nat.le_of_dvd (by omega) h₃
  change D = d + oddInputs d n
  exact le_antisymm h₄ (by
    by_contra! hx
    have hh := Nat.le_of_dvd (Nat.sub_pos_of_lt hx)
      (Nat.dvd_sub h₃ (dvd_refl D))
    omega)

theorem shortcut_periodic {n : ℕ} (hn : 0 < n) (hp : n ∈ periodicPts shortcut) :
    n ∈ periodicPts collatz := by
  apply mk_mem_periodicPts _ (isPeriodicPt_minimalPeriod collatz n)
  rw [period_eq hn hp]
  exact Nat.add_pos_left (minimalPeriod_pos_of_mem_periodicPts hp) _

theorem periods_bound {n : ℕ} (hn : 0 < n) (hp : n ∈ periodicPts shortcut)
    (hu : 2 < n) : 13 * minimalPeriod shortcut n ≤ 8 * minimalPeriod collatz n := by
  let d := minimalPeriod shortcut n
  have hc : Cycle shortcut n d := Cycle.minimal hp
  have hf : Fails n := other_disjoint hu hc n ⟨0,rfl⟩
  have hb : ∀ i < d, 32 ≤ shortcut^[i] n := by
    intro i _
    by_contra! hl
    obtain ⟨j,_,hj⟩ := Bias.small_visit _ (Bias.iter_pos hn i) hl
    exact (fails_shortcut_iterate i n).mpr hf ((reaches_iff_shortcut _).mpr ⟨j,hj⟩)
  have hw := Bias.prefix_bound d n hb
  have hd : shortcut^[d] n = n := hc.lap
  rw [hd,mul_pow,← pow_mul] at hw
  have hi := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (Nat.le_of_mul_le_mul_right hw (by positivity))
  rw [period_eq hn hp]
  change 13 * d ≤ 8 * (d + oddInputs d n)
  omega

theorem periods_compare {n : ℕ} (hn : 0 < n) (hp : n ∈ periodicPts shortcut)
    (hu : 2 < n) : 3 * minimalPeriod shortcut n < 2 * minimalPeriod collatz n := by
  have := periods_bound hn hp hu
  have := minimalPeriod_pos_of_mem_periodicPts hp
  omega

end Collatz.Phase
