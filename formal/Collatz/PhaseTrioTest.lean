import Collatz.PhaseCoincidence
import Collatz.PhaseTrio

/-!
# A target-free one-start test

After l ordinary steps and k=l+3 shortcut steps, compare the shortcut
endpoint to the ordinary endpoint and its next two states. The test
uses positive integer starts and never names a cycle. Nonmatches split
exactly into a visible repeat and no repeat. Their limits separate the
two possible types of failure of the conjecture.
-/

namespace Collatz.Phase

open Finset Function Filter Topology Mean Branch Clock
open scoped Classical

theorem trio_late {k l : ℕ → ℕ} (hk : Tendsto (cutoff 1 0 k) atTop atTop)
    (hl : Tendsto (cutoff 1 1 l) atTop atTop)
    (hh : ∀ᶠ N in atTop, l N + 3 ≤ k N) :
    Tendsto (fun N => (count (Trio (k N) (l N)) N : ℝ)/N)
      atTop (𝓝 (3*diagonalCoefficient)) := by
  have ht (i : ℕ) (hi : i < 3) :
      Tendsto (fun N => sameRate N (k N) (l N+i)) atTop (𝓝 diagonalCoefficient) := by
    refine same_late (l := fun N => l N+i) hk (tendsto_atTop_mono ?_ hl) ?_
    · intro N
      exact div_le_div_of_nonneg_right (sub_le_sub (Nat.cast_le.mpr (Nat.le_add_right _ i))
        le_rfl) (Real.sqrt_nonneg _)
    filter_upwards [hh] with N hN
    exact .inl (show l N + i < k N by omega)
  have hu := ((ht 0 (by decide)).add (ht 1 (by decide))).add (ht 2 (by decide))
  rw [show (3:ℝ)*diagonalCoefficient = diagonalCoefficient + diagonalCoefficient +
      diagonalCoefficient by ring]
  apply hu.congr
  intro N
  simp only [trio_count,Nat.cast_add,add_div,sameRate,add_zero]

def Accept (N n : ℕ) := Trio (8*bits N+3) (8*bits N) n

def VisibleMiss (N n : ℕ) := Repeated (2*(8*bits N+3)) n ∧ ¬ Accept N n

def NoRepeat (N n : ℕ) := ¬ Repeated (2*(8*bits N+3)) n

def Miss (N n : ℕ) := ¬ Accept N n

theorem accept_limit :
    Tendsto (fun N => (count (Accept N) N : ℝ)/N) atTop (𝓝 (3*diagonalCoefficient)) := by
  have hk : Tendsto (cutoff 1 0 (fun N => 8*bits N+3)) atTop atTop := by
    refine tendsto_atTop_mono ?_ linear_late
    intro N
    exact div_le_div_of_nonneg_right
      (sub_le_sub (Nat.cast_le.mpr (show 5*bits N ≤ 8*bits N+3 by omega)) le_rfl)
      (Real.sqrt_nonneg _)
  exact trio_late hk ordinary_linear_late (Eventually.of_forall (fun _ => le_rfl))

theorem accept_repeat {N n : ℕ} (h : Accept N n) :
    Repeated (2*(8*bits N+3)) n :=
  trio_repeat _ _ _ _ le_rfl h le_rfl

theorem miss_split (N : ℕ) :
    count (Miss N) N = count (VisibleMiss N) N + count (NoRepeat N) N := by
  have hq := Bias.count_separate (Miss N) (Repeated (2*(8*bits N+3))) N
  have hp : (fun n => Miss N n ∧ ¬ Repeated (2*(8*bits N+3)) n) = NoRepeat N := by
    funext n
    exact propext ⟨And.right,fun h => ⟨fun a => h (accept_repeat a),h⟩⟩
  rw [← hq,hp]
  have h : (fun n => Miss N n ∧ Repeated (2*(8*bits N+3)) n) = VisibleMiss N :=
    funext fun n => propext and_comm
  rw [h]

private theorem complement_limit {P : ℕ → ℕ → Prop} {u : ℝ}
    (ht : Tendsto (fun N => (count (P N) N : ℝ)/N) atTop (𝓝 u)) :
    Tendsto (fun N => (count (fun n => ¬P N n) N : ℝ)/N) atTop (𝓝 (1-u)) := by
  apply (tendsto_const_nhds.sub ht).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hn
  have he : (count (P N) N : ℝ) + count (fun n => ¬P N n) N = (N:ℝ) := by
    exact_mod_cast count_complement (P N) N
  rw [sub_eq_iff_eq_add',← add_div,he,div_self (Nat.cast_pos.mpr hn).ne']

theorem miss_limit :
    Tendsto (fun N => (count (Miss N) N : ℝ)/N) atTop (𝓝 (1 - 3*diagonalCoefficient)) :=
  complement_limit accept_limit

theorem no_repeat_limit :
    Tendsto (fun N => (count (NoRepeat N) N : ℝ)/N) atTop (𝓝 (1-totalMass)) := by
  apply complement_limit (P := fun N => Repeated (2*(8*bits N+3)))
  apply Bias.Rare.agree _ total_density
  refine early_repeat.sub ?_
  filter_upwards with N n _ _ hh
  have hb (h : Repeated (5*bits N) n) : Repeated (2*(8*bits N+3)) n := by
    obtain ⟨i,hi,j,hj,hij,he⟩ := h
    exact ⟨i,by omega,j,by omega,hij,he⟩
  have he : Ends n := by
    by_contra hf
    exact hh ⟨fun a => repeated_ends a,fun h => (hf h).elim⟩
  exact ⟨he,fun h => hh ⟨fun _ => he,fun _ => hb h⟩⟩

theorem visible_miss_limit :
    Tendsto (fun N => (count (VisibleMiss N) N : ℝ)/N)
      atTop (𝓝 (totalMass - 3*diagonalCoefficient)) := by
  have ht := miss_limit.sub no_repeat_limit
  rw [show 1 - 3*diagonalCoefficient - (1-totalMass) = totalMass - 3*diagonalCoefficient
    by ring] at ht
  apply ht.congr
  intro N
  rw [miss_split,Nat.cast_add,add_div,add_sub_cancel_right]

theorem miss_iff :
    Tendsto (fun N => (count (Miss N) N : ℝ)/N) atTop (𝓝 0) ↔ Conjecture := by
  rw [← three_diag_iff,eq_comm,← sub_eq_zero]
  exact ⟨fun h => tendsto_nhds_unique miss_limit h,fun h => h ▸ miss_limit⟩

theorem visible_miss_iff :
    Tendsto (fun N => (count (VisibleMiss N) N : ℝ)/N) atTop (𝓝 0) ↔
    ∀ n : ℕ, 2 < n → n ∉ periodicPts shortcut := by
  rw [← three_diag_extra_iff,eq_comm,← sub_eq_zero]
  exact ⟨fun h => tendsto_nhds_unique visible_miss_limit h,fun h => h ▸ visible_miss_limit⟩

theorem no_repeat_iff :
    Tendsto (fun N => (count (NoRepeat N) N : ℝ)/N) atTop (𝓝 0) ↔
    ∀ n : ℕ, 0 < n → Ends n := by
  rw [← no_escape_iff,eq_comm,← sub_eq_zero]
  exact ⟨fun h => tendsto_nhds_unique no_repeat_limit h,fun h => h ▸ no_repeat_limit⟩

end Collatz.Phase
