import Collatz.BiasTargets

/-!
# Visiting a periodic target tending to infinity

Once a fixed forward orbit reaches any periodic point its entire
image is finite. Tightness over fixed shortcut targets then suffices
even for an ordinary target that a shortcut might skip.
-/

namespace Collatz.Phase

open Finset Function Filter Clock Mean

private theorem hits_periodic {f : ℕ → ℕ} {n z a i j : ℕ}
    (hz : f^[i] n = z) (ha : f^[j] n = a) (hp : a ∈ periodicPts f) :
    ∃ k, f^[k] z = a := by
  let d := minimalPeriod f a
  have hd : 0 < d := minimalPeriod_pos_of_mem_periodicPts hp
  have hl : i ≤ d*i+j := by
    have := Nat.mul_le_mul_right i hd
    omega
  refine ⟨d*i+j-i, ?_⟩
  rw [← hz, ← iterate_add_apply, Nat.sub_add_cancel hl, iterate_add_apply, ha]
  exact (isPeriodicPt_minimalPeriod f a).mul_const i

private theorem orbit_bound (f : ℕ → ℕ) (z : ℕ) :
    ∃ B, ∀ a ∈ periodicPts f, (∃ k, f^[k] z = a) → a ≤ B := by
  by_cases h : ∃ i, f^[i] z ∈ periodicPts f
  · obtain ⟨i,hi⟩ := h
    let d := minimalPeriod f (f^[i] z)
    have hd : 0 < d := minimalPeriod_pos_of_mem_periodicPts hi
    refine ⟨∑ j ∈ range (i+d), f^[j] z, ?_⟩
    rintro a _ ⟨k,rfl⟩
    by_cases hk : k < i
    · exact single_le_sum (f := fun j => f^[j] z) (fun _ _ => Nat.zero_le _)
        (mem_range.mpr (by omega : k < i+d))
    have he : f^[k] z = f^[((k-i)%d)+i] z := by
      rw [iterate_add_apply, (isPeriodicPt_minimalPeriod f (f^[i] z)).iterate_mod_apply,
        ← iterate_add_apply, Nat.sub_add_cancel (by omega : i ≤ k)]
    rw [he]
    have := Nat.mod_lt (k-i) hd
    exact single_le_sum (f := fun j => f^[j] z) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr (by omega : (k-i)%d+i < i+d))
  · refine ⟨0,?_⟩
    rintro a ha ⟨i,rfl⟩
    exact (h ⟨i,ha⟩).elim

private theorem large_periodic {t : ℕ → ℕ} (ht : Tendsto t atTop atTop)
    (f : ℕ → ℕ) (hf : ∀ n z, ReachesShortcut z n → ∃ j, f^[j] n = z) :
    Bias.Rare (fun N n => t N ∈ periodicPts f ∧ ∃ j, f^[j] n = t N) := by
  apply Bias.Rare.of_targets
  intro z _
  obtain ⟨B,hB⟩ := orbit_bound f z
  have hz : Bias.Rare (fun _ _ => False) := by simp [Bias.Rare, count, anchors]
  apply hz.sub
  filter_upwards [ht.eventually (eventually_gt_atTop B)] with N hN n _ _ hn
  obtain ⟨i,hi⟩ := hf n z hn.1
  obtain ⟨j,hj⟩ := hn.2.2
  exact hN.not_ge (hB _ hn.2.1 (hits_periodic hi hj hn.2.1))

theorem shortcut_large_periodic {t : ℕ → ℕ} (ht : Tendsto t atTop atTop) :
    Bias.Rare (fun N n => t N ∈ periodicPts shortcut ∧ ReachesShortcut (t N) n) :=
  large_periodic ht shortcut (fun _ _ h => h)

theorem ordinary_large_periodic {t : ℕ → ℕ} (ht : Tendsto t atTop atTop) :
    Bias.Rare (fun N n => t N ∈ periodicPts collatz ∧ ReachesTarget (t N) n) := by
  apply large_periodic ht
  rintro n z ⟨i,hi⟩
  exact ⟨_,(Deadline.exact_time i n).trans hi⟩

end Collatz.Phase
