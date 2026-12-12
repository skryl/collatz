import Collatz.PhaseLate

/-!
# A single parity on the basin of one

At any late deterministic observation time the shortcut and ordinary
maps spend respectively one half and one third of the visiting mass
at odd inputs. Both assertions also hold for an arbitrary deterministic
nonnegative shift depending on the sample size.
-/

namespace Collatz.Phase

open Filter Topology Clock Mean Function

theorem shortcut_one : Cycle shortcut 1 2 := by
  refine ⟨by decide, rfl, ?_⟩
  intro i hi j hj he
  change i < 2 at hi
  change j < 2 at hj
  interval_cases i <;> interval_cases j <;> first | rfl | contradiction

theorem ordinary_one : Cycle collatz 1 3 := by
  refine ⟨by decide, rfl, ?_⟩
  intro i hi j hj he
  change i < 3 at hi
  change j < 3 at hj
  interval_cases i <;> interval_cases j <;> first | rfl | contradiction

private theorem parity_limit {f : ℕ → ℕ} {d : ℕ}
    (hd : Cycle f 1 d) (ho : ∀ i < d, (f^[i] 1)%2 = 1 → f^[i] 1 = 1)
    {c : ℕ → ℕ} {h : ℝ}
    (hp : HasDensity Reaches h) (hu : Uniform Reaches c h)
    (hit : ∀ n, (∃ i, f^[i] n = 1) → Reaches n)
    (exactHit : ∀ n, Reaches n → f^[c n] n = 1)
    {k : ℕ → ℕ} (hb : Tendsto
      (fun N => (count (fun n => Reaches n ∧ c n ≤ k N) N : ℝ)/N) atTop (𝓝 h)) :
    Tendsto (fun N => (count (fun n => Reaches n ∧ (f^[k N] n)%2 = 1) N : ℝ)/N)
      atTop (𝓝 (h/d)) := by
  have hv := cycle_limit hd hp hu hit exactHit hb (fun _ => 0)
  refine transfer hp hb hv (fun _ _ h => h.1) (fun _ _ h => h.1)
    (fun N n hx => hit n ⟨k N, hx⟩) ?_
  intro N n hn
  change _ ↔ f^[k N] n = 1
  rw [and_iff_right hn.1]
  have he : f^[k N] n = f^[(k N-c n)%d] 1 := by
    rw [hd.lap.iterate_mod_apply, ← exactHit n hn.1, ← iterate_add_apply,
      Nat.sub_add_cancel hn.2]
  rw [he]
  exact ⟨ho _ (Nat.mod_lt _ hd.pos), fun h => by rw [h]⟩

/-- The shortcut alternates between 1 and 2. -/
theorem shortcut_late_odd {h : ℝ} (hp : HasDensity Reaches h)
    {k : ℕ → ℕ} (hk : Tendsto (cutoff 1 0 k) atTop atTop) :
    Tendsto (fun N => (count (fun n => Reaches n ∧ (shortcut^[k N] n)%2 = 1) N : ℝ)/N)
      atTop (𝓝 (h/2)) := by
  have he : ReachesShortcut 1 = Reaches :=
    funext (fun n => propext (reaches_iff_shortcut n).symm)
  have hp' : HasDensity (ReachesShortcut 1) h := he.symm ▸ hp
  obtain ⟨_,_,hp₀,hl,_⟩ := shortcut_targets (t := 1) (by decide)
  obtain rfl := tendsto_nhds_unique hp' hp₀
  have hu : Uniform Reaches (shortcutVisit 1) h := by
    rw [← he]
    exact Joint.fst (shortcut_joint hp')
  have hb : Tendsto
      (fun N => (count (fun n => Reaches n ∧ shortcutVisit 1 n ≤ k N) N : ℝ)/N)
      atTop (𝓝 h) := by
    simp only [← he, shortcutVisit_le_iff]
    exact hl.late k hk
  have ho : ∀ i < 2, (shortcut^[i] 1)%2 = 1 → shortcut^[i] 1 = 1 := by
    intro i hi
    interval_cases i <;> decide
  simpa only [Nat.cast_ofNat] using parity_limit shortcut_one ho hp hu
    (fun n => (reaches_iff_shortcut n).mpr)
    (fun n h => shortcutVisit_spec ((reaches_iff_shortcut n).mp h)) hb

/-- The ordinary map has one odd state in its cycle of length three. -/
theorem ordinary_late_odd {h : ℝ} (hp : HasDensity Reaches h)
    {k : ℕ → ℕ} (hk : Tendsto (cutoff 1 1 k) atTop atTop) :
    Tendsto (fun N => (count (fun n => Reaches n ∧ (collatz^[k N] n)%2 = 1) N : ℝ)/N)
      atTop (𝓝 (h/3)) := by
  obtain ⟨_,_,hp₀,hl⟩ := ordinary_targets (t := 1) (by decide)
  have hp' : HasDensity (ReachesTarget 1) h := hp
  obtain rfl := tendsto_nhds_unique hp' hp₀
  have hb : Tendsto
      (fun N => (count (fun n => ReachesTarget 1 n ∧ visit 1 n ≤ k N) N : ℝ)/N)
      atTop (𝓝 h) := by
    simp only [visit_le_iff]
    exact hl.late k hk
  have ho : ∀ i < 3, (collatz^[i] 1)%2 = 1 → collatz^[i] 1 = 1 := by
    intro i hi
    interval_cases i <;> decide
  simpa only [Nat.cast_ofNat] using parity_limit ordinary_one ho hp (ordinary_uniform hp')
    (fun _ h => h) (fun _ h => visit_spec h) hb

end Collatz.Phase
