import ComponentDensity.WeightSum

/-!
# From a real weighted series to the elementary Cauchy criterion

The elementary sums use dyadic prefixes with denominator 2^M.
Divide by this denominator and apply the ordinary harmonic comparison
to each of the enlarged prefixes.
-/
namespace Collatz
open Finset Filter
open scoped Classical

theorem charge_dyadic (E : ℕ → Prop) {M k : ℕ} (hk : k≤M) :
    chargeOn E M 0 k = 2^(M-k)*2*dyadicCost E 0 1 k := by
  unfold chargeOn
  induction k with
  | zero => simp [windowSum,dyadicCost]
  | succ k ih =>
    rw [windowSum,ih (by omega),Nat.zero_add,chargeAt,dyadicCost,
      Nat.mul_zero,Nat.mul_one,Nat.pow_succ' (n := k),
      show M-k=M-(k+1)+1 by omega,Nat.pow_succ 2 (M-(k+1))]
    grind

theorem mass_high (E : ℕ → Prop) {M b : ℕ} (hm : ceilingAt b≤M) :
    (scaleMass E M b:ℝ) ≤ (2:ℝ)^M * (4*highSeries E b) := by
  have h₁ := (dyadic_compare E (extent b)).1
  have h₂ : (dyadicCost E 0 1 (extent b):ℝ) ≤
      2*(2:ℝ)^(extent b) * ∑ n ∈ range (highCut b), reciprocal E n :=
    le_trans (le_add_of_nonneg_right (by positivity)) h₁
  have hb : extent b≤M-b := (ceiling_bounds hm).2
  have hz : 2^M=(2:ℝ)^b*2^(M-b-extent b)*2^(extent b) := by
    rw [← pow_add,← pow_add,show b+(M-b-extent b)+extent b=M by unfold ceilingAt at hm;omega]
  rw [scaleMass,charge_dyadic _ hb,highSeries,unitWeight,hz]
  push_cast
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h₂ (by positivity : (0:ℝ)≤2^(M-b-extent b)*2))
    (by positivity : (0:ℝ)≤tilt b))
  apply le_of_eq
  field_simp
  ring

theorem mass_high_sum (E : ℕ → Prop) {M b d : ℕ} (hm : ceilingAt (b+d)≤M) :
    (windowSum (scaleMass E M) b d : ℝ) ≤
      (2:ℝ)^M * (4*∑ i ∈ range d, highSeries E (b+i)) := by
  induction d with
  | zero => simp [windowSum]
  | succ d ih =>
    have h := le_trans (ceiling_mono (by omega : b+d≤b+(d+1))) hm
    rw [windowSum,Nat.cast_add,sum_range_succ,mul_add,mul_add]
    exact add_le_add (ih h) (mass_high E h)

theorem sum_shift_small {f : ℕ → ℝ} (hf : ∀ i, 0≤f i) (hs : Summable f)
    {ε : ℝ} (he : 0<ε) : ∃ L, ∀ b, L≤b → ∀ d, (∑ i ∈ range d, f (b+i)) ≤ ε := by
  have e := (tendsto_order.mp hs.tendsto_sum_tsum_nat).1
    ((∑' n, f n)-ε) (sub_lt_self _ he)
  obtain ⟨L,hL⟩ := eventually_atTop.1 e
  refine ⟨L,fun b hb d => ?_⟩
  have h₁ := hL b hb
  have h₂ := hs.sum_le_tsum (range (b+d)) (fun i _ => hf i)
  rw [sum_range_add] at h₂
  linarith only [h₁,h₂]

theorem high_to_weightedFinite {E : ℕ → Prop} (h : Summable (highSeries E)) :
    WeightedFinite E := by
  intro B
  obtain ⟨L,hL⟩ := sum_shift_small (highSeries_nonneg E) h
    (by positivity : (0:ℝ)<1/(4*((B:ℝ)+1)))
  refine ⟨L,fun b hb d M hm => ?_⟩
  have e := (le_div_iff₀ (by positivity : (0:ℝ)<4*((B:ℝ)+1))).mp (hL b hb d)
  have hu := mass_high_sum E hm
  have he : ((B:ℝ)+1)*windowSum (scaleMass E M) b d ≤ (2:ℝ)^M := by
    refine le_trans (mul_le_mul_of_nonneg_left hu (by positivity)) ?_
    rw [mul_left_comm _ ((2:ℝ)^M)]
    apply mul_le_of_le_one_right (by positivity)
    linarith only [e]
  have hz : (0:ℝ)≤windowSum (scaleMass E M) b d := by positivity
  have h' : (B:ℝ)*windowSum (scaleMass E M) b d ≤ (2:ℝ)^M := by linarith only [he,hz]
  exact_mod_cast h'

theorem weightedFinite_of_summable {E : ℕ → Prop} (h : Summable (weightedReciprocal E)) :
    WeightedFinite E :=
  high_to_weightedFinite (weighted_to_high h)

end Collatz
