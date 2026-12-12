import Collatz.ClockApplication

/-!
# Concentration of first-visit clocks outside the Gaussian scale
-/

namespace Collatz.Bias

open Finset Filter Topology Collatz.Clock Collatz.Mean
open scoped Classical

/-- Density zero for a varying family, sampled through N. -/
def Rare (P : ℕ → ℕ → Prop) : Prop :=
  Tendsto (fun N => (count (P N) N : ℝ) / N) atTop (𝓝 0)

variable {P Q : ℕ → ℕ → Prop}

theorem Rare.sub (hp : Rare P)
    (he : ∀ᶠ N in atTop, ∀ n : ℕ, 0 < n → n ≤ N → Q N n → P N n) : Rare Q := by
  apply squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) _ hp
  filter_upwards [he] with N hN
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (count_mono hN)) (by positivity)

theorem Rare.union (hp : Rare P) (hq : Rare Q) :
    Rare (fun N n => P N n ∨ Q N n) := by
  have hh := Tendsto.add hp hq
  rw [add_zero] at hh
  apply squeeze_zero (fun _ => by positivity) _ hh
  intro N
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast count_or_le (P N) (Q N) N

theorem Rare.finite {p : ℕ → ℕ → ℕ → Prop} (B : ℕ)
    (h : ∀ z, 0 < z → Rare (p z)) :
    Rare (fun N n => ∃ z, 0 < z ∧ z ≤ B ∧ p z N n) := by
  induction B with
  | zero =>
    simp [Rare, count, anchors]
  | succ B ih =>
    apply (ih.union (h (B+1) (by omega))).sub
    filter_upwards with N n _ _ hh
    obtain ⟨z,hz,hu,hp⟩ := hh
    rcases lt_or_eq_of_le hu with hl|rfl
    · exact .inl ⟨z,hz,by omega,hp⟩
    · exact .inr hp

theorem count_separate (A B : ℕ → Prop) (N : ℕ) :
    count (fun n => A n ∧ B n) N + count (fun n => A n ∧ ¬B n) N = count A N := by
  have hu (U : ℕ → Prop) : anchors (fun n => A n ∧ U n) N = (anchors A N).filter U := by
    ext n
    simp only [mem_anchors,mem_filter,and_assoc]
  unfold count
  rw [hu B, hu (fun n => ¬ B n), card_filter_add_card_filter_not]

theorem Rare.rest {A : ℕ → Prop} {h : ℝ} (ha : HasDensity A h)
    (hp : Tendsto (fun N => (count (fun n => A n ∧ P N n) N : ℝ) / N)
      atTop (𝓝 h)) :
    Rare (fun N n => A n ∧ ¬P N n) := by
  have hh := Tendsto.sub ha hp
  rw [sub_self] at hh
  apply hh.congr
  intro N
  have he := count_separate A (P N) N
  change (count A N : ℝ) / N - _ = _
  rw [← he,Nat.cast_add,add_div,add_sub_cancel_left]

/-- A predicate agreeing with A off a negligible set inherits its density. -/
theorem Rare.agree {A : ℕ → Prop} {h : ℝ}
    (hp : Rare (fun N n => ¬(P N n ↔ A n))) (ha : HasDensity A h) :
    Tendsto (fun N => (count (P N) N : ℝ)/N) atTop (𝓝 h) := by
  let E := fun N n => ¬(P N n ↔ A n)
  have h₁ := Tendsto.sub ha hp
  have h₂ := Tendsto.add ha hp
  rw [sub_zero] at h₁
  rw [add_zero] at h₂
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le h₁ h₂
  · intro N
    have hm : count A N ≤ count (P N) N + count (E N) N :=
      le_trans (count_mono (by
        intro n _ _ hn
        exact or_iff_not_imp_left.mpr fun hp he => hp (he.mpr hn))) (count_or_le (P N) (E N) N)
    change (count A N:ℝ)/N - (count (E N) N:ℝ)/N ≤ (count (P N) N:ℝ)/N
    rw [sub_le_iff_le_add, ← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hm) (by positivity)
  · intro N
    have hm : count (P N) N ≤ count A N + count (E N) N :=
      le_trans (count_mono (by
        intro n _ _ hn
        exact or_iff_not_imp_left.mpr fun hp he => hp (he.mp hn))) (count_or_le A (E N) N)
    change (count (P N) N:ℝ)/N ≤ (count A N:ℝ)/N + (count (E N) N:ℝ)/N
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hm) (by positivity)

/-- A first-visit clock stays within o(w) of its center on its
visiting set, in density, for every w growing faster than the Gaussian scale. -/
theorem clock_rare {a b h : ℝ} {R : ℕ} {A : ℕ → Prop}
    {s : ℕ → ℝ} {E : ℕ → ℕ → Prop} (ht : Tracks R a b A s E)
    (hh : h ∈ Set.Icc (0:ℝ) 1) (ha : HasDensity A h)
    {w : ℕ → ℝ} (hw : Tendsto (fun N => w N / Real.sqrt (bits N)) atTop atTop) :
    Rare (fun N n => A n ∧ w N < |s n - rate a b * bits N|) := by
  let z := scale (rate a b) s
  let u := fun N => w N / Real.sqrt (bits N)
  have hc := ht.toAdditive.cos_limit ht.zero hh ha
  have hv := variance_pos ht.nontrivial
  have hlo : Rare (fun N n => A n ∧ z N n ≤ -u N) := by
    have hL : Tendsto (fun N => -u N) atTop atBot := tendsto_neg_atTop_atBot.comp hw
    have hv' := tendsto_cdf_of_cos_atBot A z hh.1 hh.2 hv hc hL
    apply (count_iff_avg (fun N n => A n ∧ z N n ≤ -u N)
      (fun _ he => ht.zero he.1) 0).mpr
    refine hv'.congr (fun N => ?_)
    unfold Passage.avg
    apply congrArg (fun x : ℝ => x / N)
    refine sum_congr rfl fun n _ => ?_
    dsimp only
    split <;> rfl
  have hhi : Rare (fun N n => A n ∧ ¬ z N n ≤ u N) := by
    have hv' := tendsto_cdf_of_cos_atTop A z hh.1 hh.2 hv hc (show Tendsto u atTop atTop from hw)
    apply Rare.rest ha
    apply (count_iff_avg (fun N n => A n ∧ z N n ≤ u N)
      (fun _ he => ht.zero he.1) h).mpr
    refine hv'.congr (fun N => ?_)
    unfold Passage.avg
    apply congrArg (fun x : ℝ => x / N)
    refine sum_congr rfl fun n _ => ?_
    dsimp only
    split <;> rfl
  apply (hlo.union hhi).sub
  filter_upwards with N n _ _ hn
  have hp : 0 < Real.sqrt (bits N) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (bits_pos N))
  simp only [z,scale,u,← neg_div,div_le_div_iff_of_pos_right hp]
  rcases lt_abs.mp hn.2 with h|h
  · exact .inr ⟨hn.1,not_le.mpr h⟩
  · exact .inl ⟨hn.1,by linarith only [h]⟩

end Collatz.Bias
