import Collatz.PhaseComponentMass
import Collatz.TraceTranslated

/-!
# Recovering mass from the sum of squared component weights

The square root gives the lower estimate. For the upper estimate,
truncate to small component representatives and apply Cauchy–Schwarz.
The constant for the discarded mass is uniform over all subfamilies.
-/

namespace Collatz.Phase

open Finset Filter Topology Function Mean Branch
open scoped Classical

variable {a p : ℕ → ℝ} {u : ℝ}

private theorem square_mul (hp : ∀ m, 0 ≤ p m) (hs : HasSum p u) (m : ℕ) :
    p m ^ 2 ≤ p m * u := by
  rw [sq]
  have h := hs.summable.sum_le_tsum {m} (fun i _ => hp i)
  rw [sum_singleton,hs.tsum_eq] at h
  exact mul_le_mul_of_nonneg_left h (hp m)

/-- The sum of squared weights of a subfamily cannot exceed
the square of its total weight. -/
theorem squares_le_mass (hp : ∀ m, 0 ≤ p m) (hs : HasSum p u) :
    (∑' m, p m ^ 2) ≤ u ^ 2 := by
  have hb := square_mul hp hs
  have hh := hs.mul_right u
  have hl := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hb hh.summable
  rw [sq u,← hh.tsum_eq]
  exact hl.tsum_le_tsum hb hh.summable

/-- Two upper bounds for the number of distinct nontrivial components
whose least representative is at most 2^R. -/
noncomputable def classBound (R : ℕ) : ℝ :=
  min ((2:ℝ)^R) (64 * (2:ℝ)^(Trace.parityEntropy * R))

theorem classBound_nonneg (R : ℕ) : 0 ≤ classBound R := by
  unfold classBound
  positivity

theorem supported_card {R : ℕ} (hd : ∀ m, HasDensity (Component m) (a m))
    (hu : ∀ m, p m ≤ a m) :
    ((((range (2^R+1)).filter fun i => 0 < p i).card : ℕ) : ℝ) ≤ classBound R := by
  let S := (range (2^R+1)).filter fun i => 0 < p i
  obtain ⟨b,_,_,hb,hp⟩ := component_law
  have hv (m : ℕ) (hm : m ∈ S) : 0 < m ∧ least m = m := by
    apply (hp m).mp
    rw [← tendsto_nhds_unique (hd m) (hb m)]
    exact lt_of_lt_of_le (mem_filter.mp hm).2 (hu m)
  have hr : S ⊆ Ico 1 (1+2^R) := by
    intro m hm
    have hh := mem_range.mp (mem_filter.mp hm).1
    exact mem_Ico.mpr ⟨(hv m hm).1,by omega⟩
  have hi (n j : ℕ) : least (shortcut^[j] n) = least n := by
    induction j with
    | zero => rfl
    | succ j ih => rw [iterate_succ_apply',least_shortcut,ih]
  refine le_min ?_ (Trace.injective_translated S 1 R hr ?_)
  · have h := card_le_card hr
    rw [Nat.card_Ico, Nat.add_sub_cancel_left] at h
    exact_mod_cast h
  · intro m hm n hn he
    exact (hv m hm).2.symm.trans ((hi m _).symm.trans
      ((congrArg least he).trans ((hi n _).trans (hv n hn).2)))

theorem submass_compressed (r : ℝ) (hr : 9659067/10000000 < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ R ≥ 8, ∀ {a p : ℕ → ℝ} {u : ℝ},
      (∀ m, HasDensity (Component m) (a m)) → HasSum a 1 →
      (∀ m, 0 ≤ p m) → (∀ m, p m ≤ a m) → HasSum p u →
      u ≤ K*r^R + Real.sqrt (classBound R * ∑' m, p m ^ 2) := by
  obtain ⟨K,hK,h⟩ := component_tail r hr
  refine ⟨K,hK,?_⟩
  intro R hR a p u hd hs hl hu hp
  let S := range (2^R+1)
  have hs' := hs.sub hp
  have ht := hs'.summable.sum_le_tsum S (fun i _ => sub_nonneg.mpr (hu i))
  rw [sum_sub_distrib,hs'.tsum_eq] at ht
  have hf : u ≤ K*r^R + ∑ i ∈ S, p i := by
    have hh : 1 - ∑ i ∈ S, a i ≤ K*r^R := (h R hR a hd).2
    linarith only [hh,ht]
  refine hf.trans (add_le_add le_rfl (Real.le_sqrt_of_sq_le ?_))
  let F := S.filter fun i => 0 < p i
  have heq : ∑ i ∈ F, p i = ∑ i ∈ S, p i := by
    apply sum_subset (filter_subset _ _)
    intro i hi hf
    exact (hl i).eq_or_lt.resolve_right (fun h => hf (mem_filter.mpr ⟨hi,h⟩)) |>.symm
  rw [← heq]
  refine (sq_sum_le_card_mul_sum_sq (s := F) (f := p)).trans ?_
  have hq : Summable (fun m => p m ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun i => pow_le_pow_left₀ (hl i) (hu i) 2) (component_squares hd hs)
  exact mul_le_mul (supported_card hd hu)
    (hq.sum_le_tsum _ (fun _ _ => sq_nonneg _)) (by positivity) (classBound_nonneg _)

theorem submass_bound (r : ℝ) (hr : 9659067/10000000 < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ R ≥ 8, ∀ {a p : ℕ → ℝ} {u : ℝ},
      (∀ m, HasDensity (Component m) (a m)) → HasSum a 1 →
      (∀ m, 0 ≤ p m) → (∀ m, p m ≤ a m) → p 1 = 0 → HasSum p u →
      u ≤ K*r^R + Real.sqrt ((2:ℝ)^R * ∑' m, p m ^ 2) := by
  obtain ⟨K,hK,h⟩ := submass_compressed r hr
  refine ⟨K,hK,?_⟩
  intro R hR a p u hd hs hl hu _ hp
  exact (h R hR hd hs hl hu hp).trans (add_le_add le_rfl
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (min_le_left _ _)
      (tsum_nonneg fun _ => sq_nonneg _))))

theorem submass_zero (hu : ∀ m, 0 ≤ p m) (hp : HasSum p u) :
    (∑' m, p m ^ 2) = 0 ↔ u = 0 := by
  have hb := square_mul hu hp
  have hl := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hb (hp.mul_right u).summable
  constructor
  · intro he
    have hh : p = fun _ => 0 := by
      ext m
      have h := hl.sum_le_tsum {m} (fun _ _ => sq_nonneg _)
      rw [sum_singleton,he] at h
      nlinarith
    rw [hh] at hp
    simpa using hp.tsum_eq.symm
  · intro he
    apply le_antisymm _ (tsum_nonneg (fun _ => sq_nonneg _))
    simpa [he] using squares_le_mass hu hp

end Collatz.Phase
