import Collatz.AdditivePairProfile
import Collatz.AdditiveDeadline
import Collatz.AdditiveInteger

/-!
# Two early summands and a finite test using a late summand
-/

namespace Collatz.Additive

open Finset Filter Topology Mean Passage
open scoped Classical

open Clock

variable {R : ℕ} {a b h : ℝ} {P : ℕ → Prop} {s : ℕ → ℝ} {E : ℕ → ℕ → Prop}

theorem nested_hit (ht : Tracks R a b P s E) : Nested (hit E) := by
  intro i j
  exact (le_total i j).imp (hit_mono ht) (hit_mono ht)

theorem hit_mean (ht : Tracks R a b P s E) {u : ℕ → ℕ} {v : ℝ}
    (hu : Tendsto (fraction E u) atTop (𝓝 v)) :
    Tendsto (fun k => avg (k+1) (hit E (u (k+1)))) atTop (𝓝 v) :=
  ((count_iff_avg (fun N => E (u N)) (fun _ he => ht.zero ((ht.event _ _).mp he).1) _).mp hu).comp
    (tendsto_add_atTop_nat 1)

/-- An arbitrary pair of deadlines in the transition of one clock. -/
theorem pair_clock (ht : Tracks R a b P s E) (hr : 0 < rate a b)
    (hh : h ∈ Set.Icc (0:ℝ) 1) (hp : HasDensity P h)
    {u v : ℕ → ℕ} {t z : ℝ} (hu : Tendsto (cutoff a b u) atTop (𝓝 t))
    (hv : Tendsto (cutoff a b v) atTop (𝓝 z)) :
    Tendsto (fun N => avg N (fun k => |pairAvg k (hit E (u (k+1))) (hit E (v (k+1))) -
      (h * gaussian a b t) * (h * gaussian a b z)|)) atTop (𝓝 0) := by
  have hf := regular_hit ht hr
  have hl := ht.law hh hp
  exact hf.pair_profile hf (nested_hit ht) (nested_hit ht) _ _
    (hit_mean ht (hl.transition _ hu)) (hit_mean ht (hl.transition _ hv))

/-- A central or shifted first coordinate and a second coordinate
that has still missed its target by a later deadline. -/
theorem pair_clock_mixed (ht : Tracks R a b P s E) (hr : 0 < rate a b)
    (hh : h ∈ Set.Icc (0:ℝ) 1) (hp : HasDensity P h)
    {u v : ℕ → ℕ} {t : ℝ} (hu : Tendsto (cutoff a b u) atTop (𝓝 t))
    (hv : Tendsto (cutoff a b v) atTop atTop) :
    Tendsto (fun N => avg N (fun k => |pairAvg k (hit E (u (k+1))) (missOnPos (hit E) (v (k+1))) -
      (h * gaussian a b t) * (1-h)|)) atTop (𝓝 0) := by
  have hf := regular_hit ht hr
  have hl := ht.law hh hp
  have hz (i : ℕ) : hit E i 0 = 0 :=
    ite_eq_right (fun he => ht.zero ((ht.event _ _).mp he).1)
  exact hf.pair_profile hf.miss_on_pos (nested_hit ht) (nested_hit ht).miss_on_pos _ _
    (hit_mean ht (hl.transition _ hu)) (avg_missOnPos hz _ (hit_mean ht (hl.late _ hv)))

/-- Count ordered decompositions into two positive summands. The first hits one
by the central deadline and the second misses by the longer deadline. -/
def missedPairs (k : ℕ) : ℕ :=
  let u := centerStep (k+1)
  let v := hundredths 723 (k+1)
  ∑ i ∈ range (k+1), if 0 < i ∧ i < k ∧
    Deadline.hit 1 u i = true ∧ Deadline.hit 1 v (k-i) ≠ true then 1 else 0

noncomputable def pairTest (k : ℕ) : ℝ := (missedPairs k : ℝ) / ↑(k+1)

theorem pairTest_eq (k : ℕ) :
    let f := hit (fun i => Deadline.By i 1)
    pairTest k = pairAvg k (f (rounded 1 1 0 (k+1))) (missOnPos f (hundredths 723 (k+1))) := by
  dsimp only [pairTest,missedPairs,pairAvg,avg]
  rw [centerStep_eq,Nat.cast_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  have hi : Deadline.By (rounded 1 1 0 (k+1)) 1 i → 0 < i := by
    intro h
    by_contra! he
    rw [show i=0 by omega] at h
    exact ordinary.zero ((ordinary.event _ _).mp h).1
  simp only [hit,missOnPos,ne_eq,Deadline.hit_iff,Nat.sub_pos_iff_lt]
  split_ifs <;> norm_num <;> grind

theorem pairTest_limit (hp : HasDensity Reaches h) :
    Tendsto (fun N => avg N (fun k => |pairTest k - (h/2)*(1-h)|)) atTop (𝓝 0) := by
  have hh : h ∈ Set.Icc (0:ℝ) 1 := isClosed_Icc.mem_of_tendsto ((density_iff _ _).mp hp)
    (Eventually.of_forall fun N => avg_bound N _ (flag_bound Reaches))
  have ht := pair_clock_mixed ordinary positive_rates.1 hh hp
    (rounded_cutoff positive_rates.1 0)
    (threshold_atTop _ (by exact_mod_cast rate_upper.1 : rate 1 1 < (723:ℕ)/(100:ℝ))
      (ratio_hundredths 723))
  rw [gaussian_half ordinary.nontrivial,← div_eq_mul_one_div] at ht
  simp_rw [pairTest_eq]
  exact ht

end Collatz.Additive
