import Collatz.ClockPrefix
import Collatz.ClockRestricted
import Collatz.ClockWindow
import Collatz.ClockSelected

/-!
# A positive lower bound for late critical windows
-/

namespace Collatz.Clock

open Finset Filter Topology Collatz.Passage
open scoped Classical


open Collatz.Mean

variable {R : ℕ} {a b h : ℝ} {P : ℕ → Prop} {s : ℕ → ℝ} {E : ℕ → ℕ → Prop}

private theorem tested_le_missed (ht : Tracks R a b P s E) (j k D X : ℕ) :
    avg X (fun n => if BalancedMerger k D n ∧ 2^(R+k) ≤ n
      then missTest P s (-(j:ℝ)) n else 0) ≤ missed E j D X := by
  let S := anchors (Avoids (E j) D) X
  unfold avg missed
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg X)
  apply le_trans (b := ∑ n ∈ range X, if n ∈ S then (1:ℝ) else 0)
  · apply sum_le_sum
    intro n hn
    rw [ht.miss]
    by_cases hm : BalancedMerger k D n ∧ 2^(R+k) ≤ n
    · rw [ite_eq_left hm]
      by_cases he : E j n
      · rw [ite_eq_left he]
        split <;> simp
      have hs : n ∈ S := mem_anchors.mpr ⟨(Nat.two_pow_pos _).trans_le hm.2,
        (mem_range.mp hn).le, fun i hi => mt (ht.agrees j k D n hm.2 hm.1 i hi).mp he⟩
      rw [ite_eq_right he, ite_eq_left hs]
    · rw [ite_eq_right hm]
      split <;> simp
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  exact Nat.cast_le.mpr (card_le_card fun _ h => (mem_filter.mp h).2)

/-- Even if the entire mass succeeds eventually, a bounded normalized
deadline leaves a positive fraction of the windows empty. The same
constant works at all sufficiently large X and all such deadlines. -/
theorem Tracks.merger_bound (ht : Tracks R a b P s E) (hh : h ∈ Set.Icc (0:ℝ) 1)
    (hp : HasDensity P h) {D : ℕ → ℕ} (hm : MergerAbundance D) (T : ℝ) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ X : ℕ in atTop, ∀ j : ℕ,
      (j:ℝ) ≤ rate a b * bits X + T * Real.sqrt (bits X) → η ≤ missed E j (D X) X := by
  obtain ⟨q,hq,hs⟩ := prefix_schedule
  obtain ⟨p,X₀,hp',hQ⟩ := hm q hq
  obtain ⟨U,hu⟩ := center_shift a b T p (by positivity)
  obtain ⟨δ,hd,Y₀,hY⟩ := ht.toAdditive.tail ht.zero hh hp ht.nontrivial U
  let η := δ / (4*(p:ℝ))
  have hη : 0 < η := by unfold η; positivity
  refine ⟨η,hη,?_⟩
  filter_upwards [eventually_ge_atTop X₀, hs R Y₀ η hη] with X hx hb
  intro j hj
  let k := prefixLength q X
  obtain ⟨t,M,hM,h₁,h₂,hk,hg,he⟩ := hb
  let Q := BalancedMerger k (D X)
  let F := missTest P s
  let z := -(j:ℝ)
  let f (w : ℕ) := avg (3^(oddInputs k w)*(2^t*M)) (F (z+(a*k+b*oddInputs k w)))
  have hpQ : Function.Periodic Q (2^k) := balancedMerger_periodic k (D X)
  have hf : Test R a b F := ht.toAdditive.miss_test
  have hδ : δ / (2*(p:ℝ)) ≤ avg (2^k) (fun w => if Q w then f w else 0) := by
    refine selected_avg hp' hpQ (hQ X hx) f (fun w => (avg_bound _ _ (hf.bound _)).1) hd ?_
    intro w _ _ hw
    let g := oddInputs k w
    let Y := 3^g*(2^t*M)
    obtain ⟨hy,hy'⟩ := hg g
    refine hY Y hy _ (hu (bits X) (bits Y) k g z ?_ ?_ ?_ hw ?_ ?_)
    · exact_mod_cast bits_pos X
    · exact_mod_cast hy'
    · exact_mod_cast hk
    · exact rank_error X k t M w ((Nat.two_pow_pos _).trans_le hM) h₁ h₂
    · simpa only [z, neg_neg] using hj
  have hres := restricted_step hf z X k t M hM h₁ h₂ Q hpQ
  have hb' : δ / (2*(p:ℝ)) ≤ missed E j (D X) X + η :=
    (hδ.trans hres).trans (add_le_add (tested_le_missed ht j k (D X) X) he)
  have het : δ / (2*(p:ℝ)) = 2*η := by unfold η; ring
  linarith only [hb',het]

theorem missed_antitone {D D' : ℕ} (E : ℕ → ℕ → Prop) (k X : ℕ) (hd : D ≤ D') :
    missed E k D' X ≤ missed E k D X := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg X)
  exact Nat.cast_le.mpr (count_mono fun n _ _ hn i hi => hn i (hi.trans_le hd))

/-- The bound is uniform over all widths up to a fixed critical
multiplier. No hypothesis on the value of the limiting density is needed. -/
theorem Tracks.critical_bound (ht : Tracks R a b P s E) {A : ℝ} (ha : 0 < A) (T : ℝ) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ X : ℕ in atTop, ∀ D ≤ criticalWidth A X, ∀ j : ℕ,
      (j:ℝ) ≤ rate a b * bits X + T * Real.sqrt (bits X) → η ≤ missed E j D X := by
  obtain ⟨h,hh,hp⟩ := density P (2^R+1) (fun n hn => (ht.invariant n hn).symm)
  obtain ⟨η,hη,hb⟩ := ht.merger_bound hh hp (critical_merger_abundance A ha) T
  refine ⟨η,hη,?_⟩
  filter_upwards [hb] with X hx
  intro D hd j hj
  exact (hx j hj).trans (missed_antitone E j X hd)

end Collatz.Clock
