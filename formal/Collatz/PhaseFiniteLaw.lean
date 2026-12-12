import Collatz.PhaseCycles

/-!
# Occupation of finite sets at one observation time

The finite-set limits give a summable sequence of limiting state
masses. They also control the tails of finite samples uniformly.
-/

namespace Collatz.Phase

open Filter Topology Finset Clock Mean Function

theorem mass_summable : Summable mass :=
  summable_of_sum_range_le mass_nonneg (fun B => finite_mass_bound (range B))

noncomputable def totalMass : ℝ := ∑' y, mass y

theorem total_le_one : totalMass ≤ 1 :=
  le_of_tendsto mass_summable.hasSum.tendsto_sum_nat
    (Eventually.of_forall fun n => finite_mass_bound (range n))

theorem sum_states (N k : ℕ) (S : Finset ℕ) :
    (count (fun n => shortcut^[k] n ∈ S) N : ℝ)/N =
      ∑ y ∈ S, (count (fun n => shortcut^[k] n = y) N : ℝ)/N := by
  let A := fun y => anchors (fun n => shortcut^[k] n = y) N
  have hd : Set.PairwiseDisjoint (S : Set ℕ) A := by
    intro x _ y _ h
    apply disjoint_left.mpr
    intro n hnx hny
    exact h ((mem_anchors.mp hnx).2.2.symm.trans (mem_anchors.mp hny).2.2)
  have hs : anchors (fun n => shortcut^[k] n ∈ S) N = S.biUnion A := by
    ext n
    simp only [A,mem_biUnion,mem_anchors]
    constructor
    · rintro ⟨hl,hu,h⟩
      exact ⟨_,h,hl,hu,rfl⟩
    · rintro ⟨_,hs,h₁,h₂,rfl⟩
      exact ⟨h₁,h₂,hs⟩
  rw [count,hs,card_biUnion hd,Nat.cast_sum,sum_div]
  rfl

theorem Profile.finite {G : ℝ} {k : ℕ → ℕ} (hg : Profile k G) (S : Finset ℕ) :
    Tendsto (fun N => (count (fun n => shortcut^[k N] n ∈ S) N : ℝ)/N)
      atTop (𝓝 ((∑ y ∈ S, mass y)*G)) := by
  simp only [sum_states,sum_mul]
  exact tendsto_finsetSum _ fun y _ => hg.state y

theorem Profile.tail {G : ℝ} {k : ℕ → ℕ} (hg : Profile k G) (B : ℕ) :
    Tendsto (fun N => (count (fun n => B ≤ shortcut^[k N] n) N : ℝ)/N)
      atTop (𝓝 (1-(∑ y ∈ range B, mass y)*G)) := by
  apply (tendsto_const_nhds.sub (hg.finite (range B))).congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with N hn
  have he : (count (fun n => shortcut^[k N] n ∈ range B) N:ℝ) +
      count (fun n => B ≤ shortcut^[k N] n) N = (N:ℝ) := by
    have hh := count_complement (fun n => shortcut^[k N] n ∈ range B) N
    simp only [mem_range,not_lt] at hh ⊢
    exact_mod_cast hh
  rw [sub_eq_iff_eq_add',← add_div,he,div_self (Nat.cast_pos.mpr hn).ne']

theorem Profile.moving_upper {G : ℝ} {k : ℕ → ℕ} (hg : Profile k G)
    {B : ℕ → ℕ} (hb : Tendsto B atTop atTop) {x : ℝ}
    (hx : 1-totalMass*G < x) :
    ∀ᶠ N in atTop, (count (fun n => B N ≤ shortcut^[k N] n) N : ℝ)/N < x := by
  have hm := (tendsto_const_nhds (x := (1:ℝ))).sub
    (mass_summable.hasSum.tendsto_sum_nat.mul_const G)
  obtain ⟨b,hu⟩ := (hm.eventually_lt_const hx).exists
  filter_upwards [(hg.tail b).eventually_lt_const hu,hb.eventually (eventually_ge_atTop b)]
    with N hn hB
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right (Nat.cast_le.mpr
    (count_mono fun _ _ _ h => hB.trans h)) (Nat.cast_nonneg N)) hn

end Collatz.Phase
