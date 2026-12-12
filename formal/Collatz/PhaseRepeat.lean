import Collatz.PhaseEscape
import Collatz.BranchComponents
import Collatz.ClockDeadline

/-!
# Repeated shortcut states and periodic components
-/

namespace Collatz.Phase

open Filter Function Clock

private theorem ends_shortcut (n : ℕ) : Ends (shortcut n) ↔ Ends n := by
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨i+1,hi⟩
  · rintro ⟨i,hi⟩
    refine ⟨i,?_⟩
    rw [← iterate_succ_apply, iterate_succ_apply']
    exact mk_mem_periodicPts (minimalPeriod_pos_of_mem_periodicPts hi)
      (isPeriodicPt_minimalPeriod shortcut (shortcut^[i] n)).apply

private theorem ends_ordinary (n : ℕ) : Ends (collatz n) ↔ Ends n := by
  by_cases h : n%2 = 0
  · rw [show collatz n = shortcut n by simp [shortcut,collatz,h],ends_shortcut]
  have he : shortcut (collatz n) = shortcut n := by
    simp [shortcut, collatz, h]
    omega
  rw [← ends_shortcut (collatz n),he,ends_shortcut]

private theorem ends_steps (n i : ℕ) : Ends (collatz^[i] n) ↔ Ends n := by
  induction i with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply', ends_ordinary, ih]

theorem ends_least (n : ℕ) : Ends n ↔ Ends (Branch.least n) := by
  obtain ⟨i,j,h⟩ := Branch.least_join n
  rw [← ends_steps n i,h,ends_steps]

def Repeated (k n : ℕ) : Prop :=
  ∃ i < k, ∃ j ≤ k, i < j ∧ shortcut^[i] n = shortcut^[j] n

theorem repeated_ends {n k : ℕ} (hr : Repeated k n) : Ends n := by
  obtain ⟨i,_,j,_,hij,he⟩ := hr
  refine ⟨i,mk_mem_periodicPts (Nat.sub_pos_of_lt hij) ?_⟩
  change shortcut^[j-i] (shortcut^[i] n) = _
  rw [← iterate_add_apply,Nat.sub_add_cancel hij.le,← he]

theorem early_repeat :
    Bias.Rare (fun N n => Ends n ∧ ¬ Repeated (5*bits N) n) := by
  apply Bias.Rare.of_targets
  intro z hz
  have ht : Bias.Rare (fun N n =>
      ReachesShortcut z n ∧ ¬ shortcutVisit z n ≤ hundredths 490 N) := by
    obtain ⟨_,_,hp,hl,_⟩ := shortcut_targets hz
    apply Bias.Rare.rest hp
    simp only [shortcutVisit_le_iff]
    apply hl.late
    exact threshold_atTop _ (by norm_num; linarith [rate_upper.2.1]) (ratio_hundredths 490)
  apply ht.sub
  by_cases he : Ends z
  · obtain ⟨i,hi⟩ := he
    let d := minimalPeriod shortcut (shortcut^[i] z)
    have hd : 0 < d := minimalPeriod_pos_of_mem_periodicPts hi
    have hj : shortcut^[d] (shortcut^[i] z) = shortcut^[i] z :=
      isPeriodicPt_minimalPeriod shortcut _
    filter_upwards [bits_atTop.eventually (eventually_ge_atTop (10*(i+d)))]
      with N hN n _ _ hn
    obtain ⟨hr,_,hn⟩ := hn
    refine ⟨hr,fun hl => hn ?_⟩
    unfold hundredths at hl
    refine ⟨i+shortcutVisit z n,by omega,d+(i+shortcutVisit z n),by omega,by omega,?_⟩
    rw [iterate_add_apply shortcut d,iterate_add_apply shortcut i,shortcutVisit_spec hr,hj]
  filter_upwards with N n _ _ hn
  obtain ⟨⟨i,hi⟩,hn,_⟩ := hn
  have hj : Branch.least n = Branch.least z := Branch.join_iff.mp
    ⟨i+oddInputs i n,0,(Deadline.exact_time i n).trans hi⟩
  rw [ends_least,hj,← ends_least] at hn
  exact (he hn).elim

end Collatz.Phase
