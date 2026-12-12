import Collatz.BarrierPlanLabels

/-!
# Power summability of both mass distributions

A small exceptional mass outside a short list controls every truncated
sum of weights. Integrate the truncations over dyadic scales.
-/

namespace Collatz.Barrier.Plan

open Finset Filter Collatz.Mean Collatz.Branch
open scoped Classical

variable (P : Scheme)

private theorem layer {a : ℕ → ℝ} {u E : ℝ} (ha : HasSum a u)
    (hp : ∀ i, 0 ≤ a i) (S : Finset ℕ) (hS : u - ∑ i ∈ S, a i ≤ E)
    (b : ℝ) (hb : 0 ≤ b) (F : Finset ℕ) :
    (∑ i ∈ F, min (a i) b) ≤ S.card*b + E := by
  have ht := ha.summable.sum_le_tsum (S ∪ F) (fun i _ => hp i)
  rw [ha.tsum_eq, ← union_sdiff_self_eq_union, sum_union disjoint_sdiff] at ht
  apply le_trans (sum_le_sum_of_subset_of_nonneg (subset_union_right (s₁ := S) (s₂ := F))
    (f := fun i => min (a i) b) (fun i _ _ => le_min (hp i) hb))
  rw [← union_sdiff_self_eq_union,sum_union disjoint_sdiff]
  apply add_le_add
  · exact (sum_le_sum (s := S) (fun i _ => min_le_right (a i) b)).trans_eq (by simp)
  · apply (sum_le_sum (s := F \ S) (fun i _ => min_le_left (a i) b)).trans
    linarith only [ht,hS]

private theorem power_step {η : ℝ} (hη : 0 < η) {x : ℝ} (hx : 0 < x)
    (q : ℕ) (hq : (1/2:ℝ)^q ≤ x) :
    x^(1-η:ℝ) ≤ ((2:ℝ)^η)^q * x := by
  rw [Real.rpow_sub hx, Real.rpow_one, div_eq_mul_inv,mul_comm x,
    ← Real.rpow_neg hx.le,Real.rpow_neg_eq_inv_rpow]
  apply mul_le_mul_of_nonneg_right _ hx.le
  have hu : x⁻¹ ≤ (2:ℝ)^q := by
    rw [one_div,inv_pow] at hq
    exact (inv_le_comm₀ hx (by positivity)).mpr hq
  apply (Real.rpow_le_rpow (by positivity) hu hη.le).trans_eq
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),mul_comm,
    Real.rpow_mul_natCast (by norm_num)]

private theorem pointwise {η : ℝ} (hη : 0 < η) (hη' : η < 1)
    {x : ℝ} (hx : 0 ≤ x) (q : ℕ) (h : x = 0 ∨ (1/2:ℝ)^q ≤ x) :
    x^(1-η:ℝ) ≤ x + ∑ j ∈ range q, ((2:ℝ)^η)^(j+1) * min x ((1/2:ℝ)^j) := by
  induction q with
  | zero =>
    rw [sum_range_zero,add_zero]
    rcases h with rfl|h
    · rw [Real.zero_rpow (by linarith : 1-η ≠ 0)]
    · have ht := power_step hη ((by positivity : 0 < (1/2:ℝ)^0).trans_le h) 0 h
      simpa using ht
  | succ q ih =>
    rw [sum_range_succ,← add_assoc]
    by_cases hm : x = 0 ∨ (1/2:ℝ)^q ≤ x
    · exact (ih hm).trans (le_add_of_nonneg_right (by positivity))
    push Not at hm
    rw [min_eq_left hm.2.le]
    apply (power_step hη (lt_of_le_of_ne hx (Ne.symm hm.1)) _ (h.resolve_left hm.1)).trans
    exact le_add_of_nonneg_left (by positivity)

private theorem powers_of_layers {a : ℕ → ℝ} {u η K r : ℝ} (ha : HasSum a u)
    (hp : ∀ i, 0 ≤ a i) (hη : 0 < η) (hη' : η < 1)
    (hK : 0 < K) (hr : 0 < r) (hr' : r * 2^η < 1)
    (layers : ∀ j : ℕ, ∀ F : Finset ℕ,
      (∑ i ∈ F, min (a i) ((1/2:ℝ)^j)) ≤ K * r^j) :
    Summable (fun i => (a i)^(1-η:ℝ)) := by
  let b := (2:ℝ)^η
  have hb : 0 < b := by unfold b; positivity
  have hs := hasSum_geometric_of_lt_one (by positivity : 0 ≤ r*b) hr'
  refine summable_of_sum_le (c := u + K*b*(1-r*b)⁻¹)
    (fun i => Real.rpow_nonneg (hp i) _) ?_
  intro F
  have hh : ∀ᶠ q : ℕ in atTop, ∀ i ∈ F, a i = 0 ∨ (1/2:ℝ)^q ≤ a i := by
    rw [eventually_all_finset]
    intro i _
    rcases (hp i).eq_or_lt with h|h
    · exact Eventually.of_forall fun _ => Or.inl h.symm
    · have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
      filter_upwards [ht.eventually (gt_mem_nhds h)] with q hq
      exact Or.inr (le_of_lt hq)
  obtain ⟨q,hq⟩ := hh.exists
  apply (sum_le_sum (s := F) (fun i hi => pointwise hη hη' (hp i) q (hq i hi))).trans
  rw [sum_add_distrib,sum_comm (s := F) (t := range q)]
  apply add_le_add ((ha.summable.sum_le_tsum F (fun i _ => hp i)).trans_eq ha.tsum_eq)
  have hsum := (hs.mul_left (K*b))
  apply le_trans _ ((hsum.summable.sum_le_tsum (range q)
    (fun _ _ => by positivity)).trans_eq hsum.tsum_eq)
  apply sum_le_sum
  intro j _
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left (layers j F) (by positivity)).trans_eq
  unfold b
  rw [pow_succ,mul_pow]
  ring

variable {r η : ℝ}

private theorem powers_of_lists (hr : P.localBase < r)
    (hη : 0 < η) (hη' : η < 1) (hg : r * (2:ℝ)^η < 1) {a : ℕ → ℝ} {u C K : ℝ} (ha : HasSum a u)
    (hp : ∀ i, 0 ≤ a i) (hC : 0 < C) (hK : 0 < K)
    (S : ℕ → Finset ℕ)
    (ht : ∀ R ≥ 8, u - ∑ i ∈ S R, a i ≤ K * r^R)
    (hl : ∀ R : ℕ, (((S R).filter fun i => 0 < a i).card:ℝ) ≤
      C * (2*P.localBase:ℝ)^R) :
    Summable (fun i => (a i)^(1-η:ℝ)) := by
  let b : ℝ := 2*P.localBase
  have hr' := P.local_pos.trans hr
  have hb : 0 < b := by unfold b; linarith [P.local_pos]
  have hbr : b*(1/2) ≤ r := by unfold b; linarith
  refine powers_of_layers ha hp hη hη'
    (show 0 < C*b^8+K*r^8 by positivity) hr' hg ?_
  intro j F
  let T := (S (j+8)).filter fun i => 0 < a i
  have he : ∑ i ∈ T, a i = ∑ i ∈ S (j+8), a i := by
    apply sum_subset (filter_subset _ _)
    intro i hi hf
    exact (hp i).eq_or_lt.resolve_right (fun h => hf (mem_filter.mpr ⟨hi,h⟩)) |>.symm
  have hh := ht (j+8) (by omega)
  rw [← he] at hh
  apply (layer ha hp T hh _ (by positivity : 0 ≤ (1/2:ℝ)^j) F).trans
  rw [add_mul (C*b^8)]
  apply add_le_add
  · apply (mul_le_mul_of_nonneg_right (hl (j+8)) (by positivity)).trans
    change C * b^(j+8) * _ ≤ _
    rw [add_comm j, pow_add, ← mul_assoc, mul_assoc (C*b^8), ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbr _) (by positivity)
  · change K*r^(j+8) ≤ _
    rw [add_comm j,pow_add,mul_assoc]

/-- Rényi power sum at order 1−η for the terminal branches. -/
theorem terminal_power_sum_local (hsu : Suitable P) (h : Paced.Local P) (h₁ : OneRate P)
    (hr : P.localBase < r) (hη : 0 < η) (hη' : η < 1) (hg : r * (2:ℝ)^η < 1)
    {a : ℕ → ℝ}
    (hd : ∀ j, HasDensity (Member j) (a j)) :
    Summable (fun j => (a j)^(1-η:ℝ)) := by
  obtain ⟨C,hC,hc⟩ := tags_card_local P hsu h₁
  obtain ⟨K,hK,ht⟩ := mass_tail_local P hsu h r hr
  obtain ⟨u,_,_,_,hu,_⟩ := subcritical_coverage
  have hp (j : ℕ) : 0 ≤ a j :=
    ge_of_tendsto (hd j) (Eventually.of_forall fun _ => by positivity)
  refine powers_of_lists P hr hη hη' hg (branch_sum hd hu) hp hC hK (fun R => tags (2^R))
    (fun R hr => (ht R hr a u hd hu).2) ?_
  intro R
  exact (Nat.cast_le.mpr (card_filter_le _ _)).trans (hc R)

/-- Rényi power sum at order 1−η for the component distribution. -/
theorem component_power_sum_local (hsu : Suitable P) (h : Paced.Local P) (h₁ : OneRate P)
    (hr : P.localBase < r) (hη : 0 < η) (hη' : η < 1) (hg : r * (2:ℝ)^η < 1)
    {a : ℕ → ℝ}
    (hd : ∀ m, HasDensity (Component m) (a m)) :
    Summable (fun m => (a m)^(1-η:ℝ)) := by
  obtain ⟨C,hC,hc⟩ := labels_card_local P hsu h₁
  obtain ⟨K,hK,ht⟩ := component_tail_local P hsu h r hr
  obtain ⟨b,hs,_,hb,hpos⟩ := component_law
  have he : b = a := funext fun m => tendsto_nhds_unique (hb m) (hd m)
  subst b
  have hp (m : ℕ) : 0 ≤ a m :=
    ge_of_tendsto (hd m) (Eventually.of_forall fun _ => by positivity)
  refine powers_of_lists P hr hη hη' hg hs hp hC hK (fun R => range (2^R+1))
    (fun R hr => (ht R hr a hd).2) ?_
  intro R
  apply le_trans _ (hc R least least_persistent)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro m hm
  obtain ⟨hm,hm'⟩ := mem_filter.mp hm
  obtain ⟨hlo,he⟩ := (hpos m).mp hm'
  exact mem_image.mpr ⟨m,mem_Icc.mpr ⟨hlo,Nat.le_of_lt_succ (mem_range.mp hm)⟩,he⟩

theorem terminal_power_sum (hsu : Suitable P) (h : Rate P)
    (hr : P.localBase < r) (hη : 0 < η) (hη' : η < 1) (hg : r * (2:ℝ)^η < 1)
    {a : ℕ → ℝ}
    (hd : ∀ j, HasDensity (Member j) (a j)) :
    Summable (fun j => (a j)^(1-η:ℝ)) :=
  terminal_power_sum_local P hsu (lowerBad_card P h) (one_of_rate P h) hr hη hη' hg hd

theorem component_power_sum (hsu : Suitable P) (h : Rate P)
    (hr : P.localBase < r) (hη : 0 < η) (hη' : η < 1) (hg : r * (2:ℝ)^η < 1)
    {a : ℕ → ℝ}
    (hd : ∀ m, HasDensity (Component m) (a m)) :
    Summable (fun m => (a m)^(1-η:ℝ)) :=
  component_power_sum_local P hsu (lowerBad_card P h) (one_of_rate P h) hr hη hη' hg hd

end Collatz.Barrier.Plan
