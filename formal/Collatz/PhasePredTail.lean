import Collatz.PhaseJointState
import Collatz.PhaseFar

/-!
# The transient mass uniformly over the observation time
-/

namespace Collatz.Phase

open Finset Filter Function Topology Mean
open scoped Classical

private theorem finite_approx (S : Finset ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ k : ℕ,
      |(count (fun n => shortcut^[k] n ∈ S) N : ℝ)/N -
        (∑ y ∈ S, mass y) * admitted N k| ≤ ε := by
  let δ := ε / ((S.card : ℝ) + 1)
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [states_uniform hd] with N hn k
  rw [sum_states, sum_mul, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
    (g := fun _ => δ) (fun y _ => (hn k y).le)).trans ?_)
  rw [sum_const, nsmul_eq_mul]
  have ht : ((S.card : ℝ)+1) * δ = ε := by
    unfold δ
    field_simp
  linarith

theorem transient_profile {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ k : ℕ, |(count (fun n => shortcut^[k] n ∉ periodicPts shortcut) N : ℝ)/N -
      (1-totalMass * admitted N k)| < ε := by
  have he' : 0 < ε/4 := by positivity
  obtain ⟨B,hB⟩ := periodic_tail he'
  obtain ⟨M,hM⟩ := eventually_atTop.mp
    (Metric.tendsto_nhds.mp mass_summable.hasSum.tendsto_sum_nat _ he')
  let S := (range (M+B)).filter (fun y => y ∈ periodicPts shortcut)
  have hm : |(∑ y ∈ S, mass y) - totalMass| < ε/4 := by
    have hsum : (∑ y ∈ S, mass y) = ∑ y ∈ range (M+B), mass y := by
      apply sum_subset (filter_subset _ _)
      exact fun y hy h => mass_eq_zero (fun hp => h (mem_filter.mpr ⟨hy,hp⟩))
    rw [hsum, ← Real.dist_eq]
    exact hM (M+B) (by omega)
  let Q := fun n => ∃ y ≥ B, y ∈ periodicPts collatz ∧ ReachesTarget y n
  filter_upwards [hB,finite_approx S he',eventually_ge_atTop (1:ℕ)] with N hb hS hp k
  let P := fun n => shortcut^[k] n ∈ periodicPts shortcut
  let A := fun n => shortcut^[k] n ∈ S
  have hlo : count A N ≤ count P N := count_mono fun _ _ _ h => (mem_filter.mp h).2
  have hup : count P N ≤ count A N + count Q N := by
    refine le_trans ?_ (count_or_le _ _ _)
    apply count_mono
    intro n hn _ h
    rcases lt_or_ge (shortcut^[k] n) (M+B) with hlt | hge
    · exact Or.inl (mem_filter.mpr ⟨mem_range.mpr hlt,h⟩)
    exact Or.inr ⟨shortcut^[k] n,by omega,shortcut_periodic (Bias.iter_pos hn _) h,
      ⟨_,Deadline.exact_time k n⟩⟩
  have h₁ := div_le_div_of_nonneg_right ((Nat.cast_le (α := ℝ)).mpr hlo) (Nat.cast_nonneg N)
  have h₂ := div_le_div_of_nonneg_right ((Nat.cast_le (α := ℝ)).mpr hup) (Nat.cast_nonneg N)
  rw [Nat.cast_add,add_div] at h₂
  have h₃ : (count P N : ℝ)/N + (count (fun n => ¬P n) N : ℝ)/N = 1 := by
    rw [← add_div,← Nat.cast_add,count_complement,div_self (Nat.cast_pos.mpr hp).ne']
  have h₄ := hS k
  change |(count A N : ℝ)/N - (∑ y ∈ S, mass y) * admitted N k| ≤ ε/4 at h₄
  have h₅ : |(∑ y ∈ S, mass y) * admitted N k - totalMass * admitted N k| < ε/4 := by
    rw [← sub_mul,abs_mul,abs_of_nonneg (admitted_mem N k).1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (admitted_mem N k).2).trans_lt hm
  change (count Q N : ℝ)/N < ε/4 at hb
  change |(count (fun n => ¬P n) N : ℝ)/N - (1-totalMass * admitted N k)| < ε
  rw [abs_le] at h₄
  rw [abs_lt] at h₅ ⊢
  constructor <;> linarith

end Collatz.Phase
