import Collatz.PhaseJointMass
import Collatz.PhaseJointCurve

/-!
# Joint endpoint frequencies, uniformly in both states and both deadlines

The mass of a fixed pair of periodic states grows according to the
minimum of the two Gaussian admission probabilities. Uniform marginal
estimates handle pairs that leave any fixed finite set.
-/

namespace Collatz.Phase

open Finset Filter Function Topology Mean Clock Branch
open scoped Classical

noncomputable def pairAdmitted (N k l : ℕ) :=
  min (admitted N k) (ordinaryAdmitted N l)

theorem pair_admitted_mem (N k l : ℕ) : pairAdmitted N k l ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_min (admitted_mem N k).1 (ordinary_admitted_mem N l).1,
    (min_le_left _ _).trans (admitted_mem N k).2⟩

private theorem marginal (k l N y z : ℕ) :
    frequency (paired k l) N (Nat.pair y z) ≤ atState N k y ∧
    frequency (paired k l) N (Nat.pair y z) ≤ frequency (collatz^[l]) N z := by
  rw [pair_frequency]
  exact ⟨div_le_div_of_nonneg_right (Nat.cast_le.mpr (count_mono fun _ _ _ h => h.1))
    (Nat.cast_nonneg _),div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (count_mono fun _ _ _ h => h.2)) (Nat.cast_nonneg _)⟩

private theorem recover {f : ℕ → ℕ} {t : ℕ} (hp : t ∈ periodicPts f) (k i : ℕ) :
    f^[k+(minimalPeriod f t - k % minimalPeriod f t+i)] t = f^[i] t := by
  let d := minimalPeriod f t
  have hd : 0 < d := minimalPeriod_pos_of_mem_periodicPts hp
  rw [add_comm k,iterate_add_apply,← iterate_mod_minimalPeriod_eq (n := k)]
  rw [← iterate_add_apply,add_right_comm,Nat.sub_add_cancel (Nat.mod_lt _ hd).le,
    add_comm,iterate_add_apply,isPeriodicPt_minimalPeriod f t]

private theorem two_states (y z : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ k l, |frequency (paired k l) N (Nat.pair y z) -
      pairMass (Nat.pair y z) * pairAdmitted N k l| < ε := by
  by_cases hy : 0 < y ∧ y ∈ periodicPts shortcut
  · by_cases hz : z ∈ periodicPts collatz
    · by_cases hm : least y = least z
      · obtain ⟨t,ht,hn,hp,hq,i,j,hi,hj,hmass⟩ := pair_atom hy.1 hy.2 hz hm
        apply all_times
        intro k
        apply all_times
        intro l
        let d := minimalPeriod shortcut t
        let e := minimalPeriod collatz t
        filter_upwards [together_uniform ht hn (Cycle.minimal hp) (Cycle.minimal hq)
          (target_density t).choose_spec.2 (fun N => d - k N % d + i)
          (fun N => e - l N % e + j) he] with N hN
        have h := hN (k N) (l N)
        rw [pair_frequency,hmass]
        simpa only [d,e,recover hp,recover hq,hi,hj,pairAdmitted] using h
      filter_upwards with N k l
      have hx (n : ℕ) : ¬(shortcut^[k] n = y ∧ collatz^[l] n = z) := by
        rintro ⟨h₁,h₂⟩
        exact hm (by
          rw [← h₁,← h₂,← Deadline.exact_time,least_iter,least_iter])
      rw [pair_frequency,pair_mass]
      simp [count,anchors,hx,hm,he]
    filter_upwards [ordinary_state_uniform z he] with N hN k l
    have hl := hN l
    rw [ordinary_mass_eq_zero hz,zero_mul,sub_zero,abs_of_nonneg
      (by unfold frequency; positivity)] at hl
    rw [pair_mass,ite_eq_right (fun h => hz h.1),zero_mul,sub_zero,
      abs_of_nonneg (by unfold frequency; positivity)]
    exact (marginal k l N y z).2.trans_lt hl
  have hx : mass y = 0 := by
    by_cases h : 0 < y
    · exact mass_eq_zero (fun hp => hy ⟨h,hp⟩)
    simp [mass,h]
  filter_upwards [state_uniform y he] with N hN k l
  have hl := hN k
  rw [hx,zero_mul,sub_zero,abs_of_nonneg (by unfold atState; positivity)] at hl
  rw [show pairMass (Nat.pair y z) = 0 by simp [pair_mass,hx],zero_mul,sub_zero,
    abs_of_nonneg (by unfold frequency; positivity)]
  exact (marginal k l N y z).1.trans_lt hl

theorem paired_states_uniform {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ k l w, |frequency (paired k l) N w -
      pairMass w * pairAdmitted N k l| < ε := by
  obtain ⟨U,N₁,h₁⟩ := tail_bound (f := shortcut) shortcut_diffuse (ε/2) (by positivity)
  obtain ⟨V,N₂,h₂⟩ := tail_bound (f := collatz) ordinary_diffuse (ε/2) (by positivity)
  obtain ⟨R,hR⟩ := eventually_atTop.mp
    (pair_mass_sum.summable.tendsto_atTop_zero.eventually_lt_const (by positivity : 0 < ε/2))
  let S := range R ∪ (range U ×ˢ range V).image Nat.pairEquiv
  have hf : ∀ᶠ N : ℕ in atTop, ∀ w ∈ S, ∀ k l, |frequency (paired k l) N w -
      pairMass w * pairAdmitted N k l| < ε := by
    apply (eventually_all_finset _).mpr
    intro w _
    rw [← Nat.pair_unpair w]
    exact two_states _ _ he
  filter_upwards [hf,eventually_ge_atTop N₁,eventually_ge_atTop N₂] with N hN hm hn k l w
  by_cases hw : w ∈ S
  · exact hN _ hw _ _
  have hr : R ≤ w := le_of_not_gt (fun h => hw (mem_union_left _ (mem_range.mpr h)))
  have h₀ : frequency (paired k l) N w ≤ ε/2 := by
    let y := (Nat.unpair w).1
    let z := (Nat.unpair w).2
    have hx := marginal k l N y z
    rw [← Nat.pair_unpair w]
    rcases lt_or_ge y U with hy|hy
    · have hz : V ≤ z := by
        by_contra! hz
        exact hw (mem_union_right _ (mem_image.mpr
          ⟨(y,z),mem_product.mpr ⟨mem_range.mpr hy,mem_range.mpr hz⟩,Nat.pair_unpair w⟩))
      exact hx.2.trans (h₂ N hn l z hz)
    exact hx.1.trans (h₁ N hm k y hy)
  have hu := (mul_le_of_le_one_right (pair_nonneg w)
    (pair_admitted_mem N k l).2).trans_lt (hR _ hr)
  have hp := mul_nonneg (pair_nonneg w) (pair_admitted_mem N k l).1
  have hq : 0 ≤ frequency (paired k l) N w := by unfold frequency; positivity
  rw [abs_lt]
  constructor <;> linarith only [h₀,hu,hp,hq,he]

/-- Two independent samples, four independently specified clocks. For
each sample both coordinates must match the other sample. -/
theorem paired_match_uniform {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ k l i j,
      |matchRate (paired k l) (paired i j) N -
        pairCoefficient * pairAdmitted N k l * pairAdmitted N i j| < ε := by
  have hs : Tendsto (fun r => ∑ w ∈ range r, pairMass w * pairMass w)
      atTop (𝓝 pairCoefficient) := by
    simpa only [pow_two] using pair_squares.tendsto_sum_nat
  filter_upwards [paired_states_uniform (show 0 < ε/3 by positivity)] with N hN k l i j
  refine lt_of_le_of_lt (match_approx (show 0 ≤ ε/3 by positivity)
    (fun w => (hN k l w).le) (fun w => (hN i j w).le) (pair_admitted_mem N i j)
    pair_nonneg pair_finite hs) ?_
  linarith

end Collatz.Phase
