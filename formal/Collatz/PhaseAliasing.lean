import Collatz.PhaseAdjacent
import Collatz.PhaseFlight
import Collatz.PhaseGap

/-!
# Separating repeated paths that meet out of phase

The two meeting tests can overlap on paths without visible repeats.
That overlap has density zero by early repetition on periodic
components and the uniform atom bound off the cycles.
-/

namespace Collatz.Phase

open Finset Filter Topology Function Clock
open scoped Classical

noncomputable def cycleRate (N : ℕ) : ℝ :=
  (((asyncMeetings (20*bits N) N).filter (fun z => Repeated (5*bits N) z.1 ∧
    z ∉ adjacent (5*bits N) (5*bits N) N)).card:ℝ)/N^2

private noncomputable def overlap (N : ℕ) :=
  (adjacent (5*bits N) (5*bits N) N).filter (fun z => ¬ Repeated (5*bits N) z.1)

private theorem overlap_rows (N : ℕ) :
    (overlap N).card ≤ ∑ x ∈ Icc 1 N, count (fun y => (x,y) ∈ overlap N) N := by
  let R := fun x => ({x} : Finset ℕ) ×ˢ anchors (fun y => (x,y) ∈ overlap N) N
  have hs : overlap N ⊆ (Icc 1 N).biUnion R := by
    rintro ⟨x,y⟩ h
    obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp (mem_filter.mp h).1).1
    exact mem_biUnion.mpr ⟨x,hx,mem_product.mpr ⟨mem_singleton_self x,
      mem_anchors.mpr ⟨(mem_Icc.mp hy).1,(mem_Icc.mp hy).2,h⟩⟩⟩
  exact (card_le_card hs).trans (card_biUnion_le.trans (by simp [R,count]))

private theorem overlap_small :
    Tendsto (fun N => ((overlap N).card:ℝ)/N^2) atTop (𝓝 0) := by
  let E := fun N n => Ends n ∧ ¬ Repeated (5*bits N) n
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [states_uniform (show 0 < ε/4 by positivity),
    early_repeat.eventually_lt_const (half_pos he),eventually_ge_atTop (1:ℕ)] with N hN hE hn
  have hn' : 0 < (N:ℝ) := Nat.cast_pos.mpr hn
  let k := 5*bits N
  have row (x : ℕ) : (count (fun y => (x,y) ∈ overlap N) N : ℝ) ≤
      (if E N x then (N:ℝ) else 0) + ε/2*N := by
    by_cases hx : E N x
    · rw [ite_eq_left hx]
      exact le_trans (Nat.cast_le.mpr (Collatz.count_le _ _))
        (le_add_of_nonneg_right (by positivity))
    rw [ite_eq_right hx,zero_add]
    by_cases hr : Repeated k x
    · have hs : anchors (fun y => (x,y) ∈ overlap N) N = ∅ := by
        ext y
        simp only [mem_anchors,notMem_empty,iff_false]
        exact fun h => (mem_filter.mp h.2.2).2 hr
      rw [count, hs, card_empty, Nat.cast_zero]
      positivity
    have hp : shortcut^[k] x ∉ periodicPts shortcut := fun h => hx ⟨⟨k,h⟩,hr⟩
    have hb (l : ℕ) : (count (fun y => shortcut^[l] y = shortcut^[k] x) N : ℝ) < ε/4*N := by
      have h := hN l (shortcut^[k] x)
      rw [mass_eq_zero hp,zero_mul,sub_zero] at h
      exact (div_lt_iff₀ hn').mp (lt_of_le_of_lt (le_abs_self _) h)
    have hu : count (fun y => (x,y) ∈ overlap N) N ≤
        count (fun y => shortcut^[k] y = shortcut^[k] x) N +
          count (fun y => shortcut^[k+1] y = shortcut^[k] x) N :=
      by
        refine le_trans (count_mono ?_) (count_or_le _ _ _)
        intro y _ _ h
        rcases (mem_filter.mp (mem_filter.mp h).1).2 with h'|h'
        · exact Or.inl h'.symm
        · exact Or.inr h'.symm
    apply le_trans (Nat.cast_le.mpr hu)
    rw [Nat.cast_add]
    linarith only [hb k,hb (k+1)]
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity),div_lt_iff₀ (by positivity)]
  apply lt_of_le_of_lt (Nat.cast_le.mpr (overlap_rows N))
  rw [Nat.cast_sum]
  apply lt_of_le_of_lt (sum_le_sum (fun x _ => row x))
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    Nat.card_Icc,Nat.add_sub_cancel]
  have hf : ((Icc 1 N).filter (E N)) = anchors (E N) N := by ext; simp [and_assoc]
  rw [hf,← count]
  change (count (E N) N:ℝ)/N < ε/2 at hE
  linarith only [mul_lt_mul_of_pos_right ((div_lt_iff₀ hn').mp hE) hn']

private theorem near_subset (N : ℕ) :
    adjacent (5*bits N) (5*bits N) N ⊆ asyncMeetings (20*bits N) N := by
  intro z hz
  obtain ⟨h,h'⟩ := mem_filter.mp hz
  have hb := bits_pos N
  have hu (n i : ℕ) : oddInputs i n ≤ i := by
    induction i generalizing n with
    | zero => simp [oddInputs]
    | succ i ih =>
      rw [oddInputs]
      have := ih (shortcut n)
      omega
  apply mem_filter.mpr
  refine ⟨h,5*bits N+oddInputs (5*bits N) z.1,by have := hu z.1 (5*bits N); omega,?_⟩
  rw [Deadline.exact_time]
  rcases h' with h'|h'
  · exact ⟨5*bits N+oddInputs (5*bits N) z.2,by have := hu z.2 (5*bits N); omega,
      h'.trans (Deadline.exact_time _ _).symm⟩
  · exact ⟨5*bits N+1+oddInputs (5*bits N+1) z.2,by have := hu z.2 (5*bits N+1); omega,
      h'.trans (Deadline.exact_time _ _).symm⟩

private theorem account (N : ℕ) :
    cycleRate N - (asyncMeetingRate N - adjacentRate (5*bits N) (5*bits N) N - flightRate N) =
      ((overlap N).card:ℝ)/N^2 := by
  let A := adjacent (5*bits N) (5*bits N) N
  let S := asyncMeetings (20*bits N) N
  let R := fun z : ℕ × ℕ => Repeated (5*bits N) z.1
  have h₁ := card_filter_add_card_filter_not (s := S) R
  have h₂ := card_filter_add_card_filter_not (s := A) R
  have h₃ : (A.filter R).card + (S.filter (fun z => R z ∧ z ∉ A)).card =
      (S.filter R).card := by
    have h₄ : (S.filter R).filter (fun z => z ∈ A) = A.filter R := by
      ext z
      simp only [mem_filter]
      exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨near_subset _ h.1,h.2⟩,h.1⟩⟩
    rw [← h₄,← filter_filter]
    exact card_filter_add_card_filter_not _
  have he : (S.filter (fun z => R z ∧ z ∉ A)).card + A.card +
      (S.filter (fun z => ¬ R z)).card = S.card + (A.filter (fun z => ¬ R z)).card := by omega
  have hc := congrArg (fun n : ℕ => (n:ℝ)/N^2) he
  simp only [Nat.cast_add,add_div] at hc
  unfold cycleRate asyncMeetingRate adjacentRate flightRate overlap
  unfold S A R at hc
  linarith only [hc]

theorem cycle_reduce :
    Tendsto (fun N => cycleRate N - (syncGap N - flightRate N)) atTop (𝓝 0) := by
  have hl : Tendsto (fun N => 2*energy (5*bits N) N -
      adjacentRate (5*bits N) (5*bits N) N) atTop (𝓝 0) := by
    simpa using ((late_energy_limit linear_late).const_mul 2).sub
      (adjacent_limit linear_late linear_late)
  rw [← add_zero (0:ℝ)]
  apply (overlap_small.add hl).congr
  intro N
  rw [← account,syncGap]
  ring

end Collatz.Phase
