import Collatz.MeanApplication
import Collatz.PassageUniform

/-!
# Limiting first-landing probabilities

The exceptional event includes a first landing in a prescribed set
and the absence of any landing. The convergence is uniform over all
such sets at each fixed threshold.
-/

namespace Collatz.Mean

open Collatz.Descent Finset Filter Topology
open scoped Classical

def BadLanding (R : ℕ) (A : Finset ℕ) (n : ℕ) : Prop :=
  ∀ i : ℕ, FirstHit R n i → shortcut^[i] n ∈ A

private theorem next_hit {R n : ℕ} (hn : 2^R < n) (i : ℕ) :
    FirstHit R n (i+1) ↔ FirstHit R (shortcut n) i := by
  constructor
  · rintro ⟨h₁,h₂⟩
    exact ⟨h₁, fun j hj => h₂ (j+1) (by omega)⟩
  · rintro ⟨h₁,h₂⟩
    refine ⟨h₁,?_⟩
    rintro (_ | j) hj
    · exact hn
    exact h₂ j (by omega)

theorem landing_step (R : ℕ) (A : Finset ℕ) (n : ℕ) (hn : 2^R + 1 ≤ n) :
    BadLanding R A (shortcut n) ↔ BadLanding R A n := by
  constructor
  · rintro h (_ | i) hi
    · exact (Nat.not_lt_of_ge hi.1 hn).elim
    exact h i ((next_hit hn i).mp hi)
  · exact fun h i hi => h (i+1) ((next_hit hn i).mpr hi)

theorem landing_density (R : ℕ) (A : Finset ℕ) :
    ∃ h : ℝ, h ∈ Set.Icc (0:ℝ) 1 ∧ HasDensity (BadLanding R A) h :=
  density _ _ (landing_step R A)

theorem landing_uniform (R : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ A : Finset ℕ, ∀ l : ℝ,
    HasDensity (BadLanding R A) l → |(count (BadLanding R A) N : ℝ)/N - l| ≤ ε := by
  obtain ⟨N₀,h⟩ := uniform_density (2^R+1) ε he
  exact ⟨N₀, fun N hn A => h N hn _ (landing_step R A)⟩

/-- The constants in the upper bound are uniform in the barrier and
the landing sites, even though the convergence cutoff may depend on R. -/
theorem limiting_landing (c : ℝ) (hc : 1 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ R ≥ 8, ∀ A : Finset ℕ, ∀ h : ℝ,
    HasDensity (BadLanding R A) h →
      h ≤ K * c^R * ((9659067/10000000:ℝ)^R + A.card / (2:ℝ)^R) := by
  obtain ⟨K,hK,h⟩ := Passage.uniform_landing c hc
  refine ⟨K,hK,?_⟩
  intro R hR A l hl
  apply le_of_tendsto hl
  filter_upwards [eventually_ge_atTop ((2:ℕ)^R)] with N hn
  have hp : (0:ℝ) < N := Nat.cast_pos.mpr ((Nat.two_pow_pos _).trans_le hn)
  have hsub : anchors (BadLanding R A) N ⊆
      (Icc 1 N).filter (Rejected R A (128*(N.log2+1))) := by
    intro n hu
    obtain ⟨ha,hb,hs⟩ := mem_anchors.mp hu
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨ha,hb⟩, fun i _ => hs i⟩
  apply (div_le_iff₀ hp).mpr
  apply ((Nat.cast_le (α := ℝ) |>.mpr (card_le_card hsub)).trans (h R hR N hn A)).trans
  exact le_of_eq (by ring)

def LandsIn (R : ℕ) (A : Finset ℕ) (n : ℕ) : Prop :=
  ∃ i : ℕ, FirstHit R n i ∧ shortcut^[i] n ∈ A

theorem landsIn_density (R : ℕ) (A : Finset ℕ) :
    ∃ h : ℝ, h ∈ Set.Icc (0:ℝ) 1 ∧ HasDensity (LandsIn R A) h := by
  apply density _ (2^R+1)
  intro n hn
  constructor
  · rintro ⟨i,hi,ha⟩
    exact ⟨i+1,(next_hit hn i).mpr hi,ha⟩
  · rintro ⟨_ | i,hi,ha⟩
    · exact (Nat.not_lt_of_ge hi.1 hn).elim
    exact ⟨i,(next_hit hn i).mp hi,ha⟩

/-- For an invariant set, the limiting frequency of entering its
low part approximates the entire density with a uniform error. -/
theorem limiting_approx (r : ℝ) (hr : 9659067/10000000 < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℕ, ∀ P : ℕ → Prop, (∀ n, P (shortcut n) ↔ P n) →
      ∀ h l : ℝ, HasDensity P h → HasDensity (LandsIn R (anchors P (2^R))) l →
      h-l ∈ Set.Icc (0:ℝ) (K*r^R) := by
  obtain ⟨K,hK,h⟩ := Passage.uniform_avoidance r hr
  refine ⟨K,hK,?_⟩
  intro R P hp u v hu hv
  have he (n i : ℕ) : P (shortcut^[i] n) ↔ P n := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', hp, ih]
  let Q := LandsIn R (anchors P (2^R))
  have hq (n : ℕ) (hn : Q n) : P n := by
    obtain ⟨i,_,hi⟩ := hn
    exact (he _ _).mp (mem_anchors.mp hi).2.2
  have hs (n t : ℕ) (hn : 0 < n) (hn' : P n) : Q n ∨ Descent.Avoids R t n := by
    by_cases hl : Q n
    · exact Or.inl hl
    right
    have hre : Rejected R ∅ t n := by
      intro i _ hi
      have pos (j : ℕ) : 0 < shortcut^[j] n := by
        induction j with
        | zero => exact hn
        | succ i ih => rw [Function.iterate_succ_apply']; exact shortcut_pos ih
      exact (hl ⟨i,hi,mem_anchors.mpr ⟨pos i,hi.1,(he n i).mpr hn'⟩⟩).elim
    simpa only [rejected_iff, notMem_empty, and_false, exists_false, or_false] using hre
  unfold HasDensity at hu hv
  refine isClosed_Icc.mem_of_tendsto (hu.sub hv) ?_
  filter_upwards [eventually_ge_atTop (1:ℕ)] with N hn
  let t := 128*(N.log2+1)
  have hpN : (0:ℝ) < N := Nat.cast_pos.mpr hn
  have h₁ := count_mono (P := Q) (Q := P) (X := N) (fun n _ _ => hq n)
  have h₂ := (count_mono (P := P) (Q := fun n => Q n ∨ Descent.Avoids R t n) (X := N)
    (fun n hl _ => hs n t hl)).trans (count_or_le _ _ _)
  change (count P N : ℝ)/N - (count Q N : ℝ)/N ∈ _
  rw [← sub_div]
  have h₃ : (count (Descent.Avoids R t) N : ℝ) ≤ K * N * r^R := h R N
  refine ⟨div_nonneg (sub_nonneg.mpr (by exact_mod_cast h₁)) hpN.le,
    (div_le_iff₀ hpN).mpr ?_⟩
  have h₄ : (count P N:ℝ) ≤ count Q N + (count (Descent.Avoids R t) N:ℝ) := by
    exact_mod_cast h₂
  linarith only [h₃,h₄]

end Collatz.Mean
