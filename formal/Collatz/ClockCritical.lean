import Collatz.ClockBound

/-!
# Necessary and sufficient deadlines at bounded critical width
-/

namespace Collatz.Clock

open Finset Filter Topology Collatz.Passage
open scoped Classical


open ProbabilityTheory Collatz.Mean

variable {R : ℕ} {a b A : ℝ} {s : ℕ → ℝ} {E : ℕ → ℕ → Prop}

theorem Tracks.failure_bound (ht : Tracks R a b Reaches s E)
    (ha : 0 < A) (hc : ¬ Conjecture) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ X : ℕ in atTop,
      ∀ D ≤ criticalWidth A X, ∀ j : ℕ, η ≤ missed E j D X := by
  unfold Conjecture at hc
  push Not at hc
  obtain ⟨n,hn,hf⟩ := hc
  obtain ⟨d,N,hd,h⟩ := counterexample_forces_critical_misses hn
    (fun ⟨k,hk⟩ => hf k hk) A ha
  refine ⟨1/(d:ℝ),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (N+1)] with X hx
  intro D hD j
  have hm : count (Misses (criticalWidth A X)) X ≤ count (Avoids (E j) D) X := by
    apply count_mono
    intro n _ _ hw i hi hj
    exact hw i (hi.trans_le hD) ((ht.event j _).mp hj).1
  have his := (h X (by omega)).trans (Nat.mul_le_mul_left _ hm)
  have hp : 0 < (X:ℝ) := Nat.cast_pos.mpr (by omega)
  unfold missed
  rw [div_le_div_iff₀ (by positivity) hp, one_mul, mul_comm _ (d:ℝ)]
  exact_mod_cast his

/-- Under universal convergence, sufficiently many additional square root
units suffice for any requested tolerance, uniformly in the deadline. -/
theorem Tracks.success_bound (ht : Tracks R a b Reaches s E)
    (hr : 0 < rate a b) (hc : Conjecture) {ε : ℝ} (he : 0 < ε) :
    ∃ T : ℝ, ∀ᶠ X : ℕ in atTop, ∀ D ≥ 1, ∀ j : ℕ,
      rate a b * bits X + T * Real.sqrt (bits X) ≤ (j:ℝ) → missed E j D X < ε := by
  obtain ⟨h,_,_,heq,hp,_⟩ := subcritical_coverage
  rw [heq.mpr hc] at hp
  have hl := ht.law (by simp : (1:ℝ) ∈ Set.Icc (0:ℝ) 1) hp
  have hu : Tendsto (gaussian a b) atTop (𝓝 1) := by
    apply (tendsto_cdf_atTop (gaussianReal 0 (variance a b).toNNReal)).congr
    intro t
    rw [cdf_eq_real]
    rfl
  obtain ⟨T,hT⟩ := (hu.eventually (lt_mem_nhds
    (show 1-ε < (1:ℝ) by linarith))).exists
  have h₁ := full_fraction (hl.transition _ (rounded_cutoff hr T))
  rw [one_mul] at h₁
  refine ⟨T,?_⟩
  filter_upwards [h₁.eventually (gt_mem_nhds
    (show 1-gaussian a b T < ε by linarith))] with X hx
  intro D hd j hj
  have hle : rounded a b T X ≤ j := Nat.floor_le_of_le hj
  refine lt_of_le_of_lt ?_ hx
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg X)
  apply Nat.cast_le.mpr
  apply count_mono
  intro n _ _ hn h'
  obtain ⟨hs,hj'⟩ := (ht.event _ _).mp h'
  apply hn 0 hd
  rw [Nat.add_zero]
  exact (ht.event _ _).mpr ⟨hs,hj'.trans (Nat.cast_le.mpr hle)⟩

/-- The sample sequence may grow as slowly as desired. Width and
deadline are chosen at each sample. Both directions use the same sequence. -/
theorem Tracks.sequence_iff (ht : Tracks R a b Reaches s E)
    (hr : 0 < rate a b) (ha : 0 < A) {D : ℕ → ℕ} (k X : ℕ → ℕ)
    (hX : Tendsto X atTop atTop)
    (hd : ∀ᶠ i in atTop, 1 ≤ D (X i) ∧ D (X i) ≤ criticalWidth A (X i)) :
    Tendsto (fun i => missed E (k (X i)) (D (X i)) (X i)) atTop (𝓝 0) ↔
      Conjecture ∧ Tendsto (fun i => cutoff a b k (X i)) atTop atTop := by
  constructor
  · intro hm
    constructor
    · by_contra hc
      obtain ⟨η,hη,he⟩ := ht.failure_bound ha hc
      obtain ⟨i,hh,hi,hd'⟩ :=
        ((hm.eventually (gt_mem_nhds hη)).and ((hX.eventually he).and hd)).exists
      exact (hi _ hd'.2 _).not_gt hh
    refine tendsto_atTop.mpr fun T => ?_
    obtain ⟨η,hη,he⟩ := ht.critical_bound ha T
    filter_upwards [hm.eventually (gt_mem_nhds hη), hX.eventually he, hd]
      with i hh hi hd'
    unfold cutoff
    have hp := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (bits_pos (X i)) : 0 < (bits (X i):ℝ))
    apply (le_div_iff₀ hp).mpr
    have h := lt_of_not_ge fun hj => (hi _ hd'.2 (k (X i)) hj).not_gt hh
    linarith only [h]
  rintro ⟨hc,hk⟩
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨T,ht⟩ := ht.success_bound hr hc he
  filter_upwards [hX.eventually ht, hd, hk.eventually (eventually_ge_atTop T)]
    with i hi hd' hk'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (missed_nonneg _ _ _ _)]
  apply hi _ hd'.1
  have hp := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (bits_pos (X i)) : 0 < (bits (X i):ℝ))
  have h := (le_div_iff₀ hp).mp hk'
  linarith only [h]

theorem Tracks.critical_iff (ht : Tracks R a b Reaches s E)
    (hr : 0 < rate a b) (ha : 0 < A) {D : ℕ → ℕ} (k : ℕ → ℕ)
    (hd : ∀ᶠ X in atTop, 1 ≤ D X ∧ D X ≤ criticalWidth A X) :
    Tendsto (fun X => missed E (k X) (D X) X) atTop (𝓝 0) ↔
      Conjecture ∧ Tendsto (cutoff a b k) atTop atTop :=
  ht.sequence_iff hr ha k id tendsto_id hd

/-- For a liminf of zero it is enough, and necessary, that the centered
deadline take arbitrarily large values at arbitrarily large samples. -/
theorem Tracks.sparse_iff (ht : Tracks R a b Reaches s E)
    (hr : 0 < rate a b) (ha : 0 < A) {D : ℕ → ℕ} (k : ℕ → ℕ)
    (hd : ∀ᶠ X in atTop, 1 ≤ D X ∧ D X ≤ criticalWidth A X) :
    (∀ ε : ℝ, 0 < ε → ∃ᶠ X in atTop, missed E (k X) (D X) X < ε) ↔
      Conjecture ∧ ∀ T : ℝ, ∃ᶠ X in atTop, T < cutoff a b k X := by
  constructor
  · intro hm
    constructor
    · by_contra hc
      obtain ⟨η,hη,he⟩ := ht.failure_bound ha hc
      obtain ⟨X,hh,hi,hd'⟩ := ((hm η hη).and_eventually (he.and hd)).exists
      exact (hi _ hd'.2 _).not_gt hh
    intro T
    obtain ⟨η,hη,he⟩ := ht.critical_bound ha T
    apply ((hm η hη).and_eventually (he.and hd)).mono
    rintro X ⟨hh,hi,hd'⟩
    unfold cutoff
    have hp := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (bits_pos X) : 0 < (bits X:ℝ))
    apply (lt_div_iff₀ hp).mpr
    have h := lt_of_not_ge fun hj => (hi _ hd'.2 (k X) hj).not_gt hh
    linarith only [h]
  rintro ⟨hc,hk⟩ ε he
  obtain ⟨T,hT⟩ := ht.success_bound hr hc he
  apply ((hk T).and_eventually (hT.and hd)).mono
  rintro X ⟨hh,hi,hd'⟩
  apply hi _ hd'.1
  have hp := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (bits_pos X) : 0 < (bits X:ℝ))
  have h := (lt_div_iff₀ hp).mp hh
  linarith only [h]

theorem tiny_iff (c : ℕ → ℕ) :
    (∀ d N : ℕ, ∃ X ≥ N, d * c X < X) ↔
      ∀ ε : ℝ, 0 < ε → ∃ᶠ X in atTop, (c X : ℝ)/X < ε := by
  constructor
  · intro h ε he
    obtain ⟨d,hd⟩ := exists_nat_gt (1/ε)
    have hp : 0 < (d:ℝ) := lt_trans (by positivity) hd
    apply frequently_atTop.mpr
    intro N
    obtain ⟨X,hX,hc⟩ := h d N
    have hx : 0 < (X:ℝ) := Nat.cast_pos.mpr (by omega)
    refine ⟨X,hX,lt_trans ?_ ((div_lt_iff₀ hp).mpr ?_ : 1/(d:ℝ) < ε)⟩
    · rw [div_lt_div_iff₀ hx hp, one_mul, mul_comm]
      exact_mod_cast hc
    rw [mul_comm]
    exact (div_lt_iff₀ he).mp hd
  intro h d N
  obtain ⟨X,hX,hc⟩ := frequently_atTop.mp
    (h (1/((d+1:ℕ):ℝ)) (by positivity)) (N+1)
  have hx : 0 < (X:ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_lt_div_iff₀ hx (by positivity), one_mul, mul_comm] at hc
  have h₁ : (d+1)*c X < X := by exact_mod_cast hc
  exact ⟨X,by omega,lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_succ d)) h₁⟩

end Collatz.Clock
