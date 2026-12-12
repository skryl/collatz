import Collatz.CutTailWalk
import Collatz.CutTailGaps

/-!
# Only long survivors can contribute at late observation times
-/

namespace Collatz.Cut.Tail

open Finset Function Filter
open scoped Classical

/-- Any inverse-offset estimate of this form suffices for the argument. -/
def RootPrice (C : ℝ) : Prop := ∀ a : ℕ, ∀ x : ℝ, 0 ≤ x →
    ((roots a x).card:ℝ) ≤ 3^a * (C/(x+1/3)^2)

private theorem root_test {C : ℝ} (h : RootPrice C) {x : ℕ}
    (hx : 0 < x) (A : ℕ) :
    ((test A x).card:ℝ) ≤ period A * (9*C/8 * cost x) := by
  unfold test cost
  split
  · simp
  apply (Nat.cast_le.mpr (card_project _ _ _)).trans
  have hp : 0 ≤ child (x:ℝ) 1 := by
    have hh : (1:ℝ) ≤ x := by exact_mod_cast hx
    unfold child; rw [pow_one]; linarith
  apply (h _ _ hp).trans
  rw [show child x 1+1/3=2*x/3 by unfold child; ring,period]
  push_cast
  rw [div_pow,mul_pow,div_div_eq_mul_div]
  apply le_of_eq; ring

private theorem time_cost {C : ℝ} (hC : 0 ≤ C) (h : RootPrice C) {x : ℕ}
    (hx : 0 < x) (A N : ℕ) :
    ((times A x N).card:ℝ) ≤ ((N:ℝ)+period A) * (9*C/8) * cost x := by
  have hu : ((N/period A+1:ℕ):ℝ)*period A ≤ (N:ℝ)+period A := by
    exact_mod_cast (show (N/period A+1)*period A ≤ N+period A by
      rw [Nat.add_mul,one_mul]; exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _)
  apply (Nat.cast_le.mpr (times_bound A x N)).trans
  rw [Nat.cast_mul]
  apply (mul_le_mul_of_nonneg_left (root_test h hx A) (Nat.cast_nonneg _)).trans
  rw [← mul_assoc, mul_assoc ((N:ℝ)+period A)]
  exact mul_le_mul_of_nonneg_right hu (mul_nonneg (by positivity) (cost_nonneg x))

noncomputable def transient (M : ℕ) := 2^21*M * (21+waitTime M)

private def outcome (x j : ℕ) := (oddInputs j x,shortcut^[j] x)

private noncomputable def earlyResults (M : ℕ) :=
  ((range (2^21*M)) ×ˢ (range (21+waitTime M))).image
    (fun p : ℕ × ℕ => outcome p.1 p.2)

private def qualifies (M x : ℕ) : Prop := ∀ i ≤ 21, M ≤ shortcut^[i] x

private noncomputable def eligible (M A : ℕ) :=
  (range (2^(A+1))).filter (qualifies M)

private theorem eligible_iff {M x A : ℕ} :
    x ∈ eligible M A ↔ x < 2^(A+1) ∧ ∀ i ≤ 21, M ≤ shortcut^[i] x := by
  rw [eligible,mem_filter,mem_range]
  rfl

private noncomputable def laterResults (M A N : ℕ) :=
  (eligible M A).biUnion fun x => (times A x N).image (outcome x)

private theorem earlyResults_bound (M : ℕ) :
    (earlyResults M).card ≤ transient M := by
  unfold earlyResults
  apply card_image_le.trans
  rw [card_product,card_range,card_range,transient]

private theorem laterResults_bound {C : ℝ} (hC : 0 ≤ C) (h : RootPrice C)
    {M : ℕ} (hm : 16777216 ≤ M) (A N : ℕ) :
    ((laterResults M A N).card : ℝ) ≤ ((N:ℝ)+period A) * (9*C/8*momentCap M) := by
  have hs : ∀ x ∈ eligible M A, ∀ i ≤ 21, M ≤ shortcut^[i] x :=
    fun _ hx => (eligible_iff.mp hx).2
  have hb : (laterResults M A N).card ≤ ∑ x ∈ eligible M A, (times A x N).card := by
    apply card_biUnion_le.trans
    exact sum_le_sum (fun _ _ => card_image_le)
  apply (Nat.cast_le.mpr hb).trans
  rw [Nat.cast_sum,← mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (moment_bound_of_survival hm hs) (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro x hx
  have hl : M ≤ x := hs _ hx 0 (by decide)
  exact time_cost hC h (by omega) _ _

private theorem cover_survival {M : ℕ} (hm : ∀ x : ℕ, 0 < x → x < M → Reaches x)
    (A U : ℕ) :
    exceptions (A+1) U ⊆ ↑(earlyResults M ∪ laterResults M A (horizon A U)) := by
  rintro ⟨u,w⟩ ⟨hu,hw,a,ha,hA,k,hk⟩
  change 2 < w at hw
  obtain ⟨x,j,hx,hb,hq,hz,ht⟩ := necessary ha hA (by omega) hk
  change u ≤ U at hu
  change shortcut^[j] x = w at hz
  change oddInputs j x = u at hq
  subst u w
  apply mem_union.mpr
  by_cases hs : qualifies M x
  · exact Or.inr (mem_biUnion.mpr ⟨x,eligible_iff.mpr ⟨hb,hs⟩,
      mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr (time_bound hx hb hw hu),ht⟩,rfl⟩⟩)
  have hj : j < 21+waitTime M := lt_of_not_ge (fun hh => hs (survives hm hx hw hh))
  unfold qualifies at hs
  push Not at hs
  obtain ⟨i,hi,hy⟩ := hs
  have hl : x < 2^21*M := by
    calc
      _ ≤ 3^oddInputs i x*x := Nat.le_mul_of_pos_left _ (by positivity)
      _ ≤ 2^i*shortcut^[i] x := Digit.homogeneous_le i x
      _ < 2^i*M := Nat.mul_lt_mul_of_pos_left hy (by positivity)
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hi)
  exact Or.inl (mem_image.mpr ⟨(x,j),mem_product.mpr
    ⟨mem_range.mpr hl,mem_range.mpr hj⟩,rfl⟩)

theorem survival_count {C : ℝ} (hC : 0 ≤ C) (h : RootPrice C)
    {M : ℕ} (hM : 16777216 ≤ M) (hm : ∀ x : ℕ, 0 < x → x < M → Reaches x)
    (A U : ℕ) :
    ((exceptions (A+1) U).ncard : ℝ) ≤
      transient M + ((horizon A U:ℝ)+period A) * (9*C/8*momentCap M) := by
  apply (Nat.cast_le.mpr (Set.ncard_le_ncard
    (cover_survival hm A U) (finite_toSet _))).trans
  rw [Set.ncard_coe_finset]
  apply (Nat.cast_le.mpr (card_union_le _ _)).trans
  rw [Nat.cast_add]
  exact add_le_add (Nat.cast_le.mpr (earlyResults_bound M)) (laterResults_bound hC h hM _ _)

noncomputable def survivalRate (C : ℝ) (M : ℕ) := 233/147*(9*C/8*momentCap M)

theorem survival_rate {C : ℝ} (hC : 0 ≤ C) (h : RootPrice C)
    {M : ℕ} (hM : 16777216 ≤ M) (hm : ∀ x : ℕ, 0 < x → x < M → Reaches x) :
    DensityRate (survivalRate C M) :=
  densityRate_of_bound (I:=transient M) (c:=9*C/8*momentCap M)
    (by unfold momentCap; positivity) (survival_count hC h hM hm)

end Collatz.Cut.Tail
