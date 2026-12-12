import Collatz.BarrierPlanCover
import Collatz.AdaptiveCover

/-!
# An earlier stop for the adaptive schedule

Stop the original geometric schedule at the lifted rank, reserving
enough time for all the short stages that may follow.
-/

namespace Collatz.Barrier.Plan

open Finset Collatz.Descent
open scoped Classical

variable (P : Scheme)

/-- Every unfinished adaptive stage still has the final descent budget. -/
def Enough : Prop := ∀ {R q r t : ℕ}, P.liftRank R < q →
  Adaptive.Ready (P.stage R) r q t → t + q + P.budget R ≤ 128*r

theorem enough (n m S : ℕ) (hn : n + m = 128) (hm : n ≤ 127)
    (hs : S * 9^m ≤ 8 * 10^m)
    (hb : ∀ R, P.budget R ≤ n * P.stage R)
    (hg : ∀ R q, P.liftRank R < q → P.stage R < S * (q - P.stage R)) : Enough P := by
  intro R q r t hq h
  have hv := hb R
  have hp := (P.scales R).2.1.trans_lt hq
  rcases h with ht | ⟨i,_,_,ht,hz⟩
  · have := Nat.mul_le_mul_right (P.stage R) hm
    omega
  have hi : n+1 ≤ i := by
    by_contra! hu
    have he : S * (9:ℕ)^(128-i) ≤ 8 * 10^(128-i) := by
      obtain ⟨j,h⟩ := Nat.exists_eq_add_of_le (show m ≤ 128-i by omega)
      rw [h,pow_add,pow_add,← mul_assoc,← mul_assoc]
      exact Nat.mul_le_mul hs (Nat.pow_le_pow_left (by decide) _)
    have he' := (Nat.mul_le_mul_right (q-P.stage R) he).trans hz
    rw [mul_comm S, mul_assoc] at he'
    exact (hg R q hq).not_ge (Nat.le_of_mul_le_mul_left he' (by positivity))
  have hu := Nat.mul_le_mul_right (P.stage R) hi
  rw [Nat.succ_mul] at hu
  omega

theorem route (hen : Enough P) {R r n : ℕ} (hR : 10000000 ≤ R) (hn : n ∈ octave r)
    (hm : Descent.Avoids R (128*r) n) (q : ℕ) (hq : P.liftRank R < q) (hr : q ≤ r)
    {t s : ℕ} (ht : Adaptive.Ready (P.stage R) r q t) (hu : shortcut^[t] n ≤ 2^q)
    (ha : Near q n t (shortcut^[t] n) s) :
    n ∈ Adaptive.exceptions r (P.stage R) ∪
        landingCover r (P.liftRank R) (lowerBad P R (P.liftRank R)) := by
  induction q using Nat.strong_induction_on generalizing t s with
  | h q ih =>
    obtain ⟨hlR,huR,_,_⟩ := P.scales R
    have hq' : P.stage R < q := by omega
    have hq'' : 8 ≤ q := by omega
    have ht' := hen hq ht
    let p := max (P.liftRank R) (Adaptive.nextRank (P.stage R) q)
    obtain ⟨_, h₁, h₂, _⟩ := Adaptive.rank_bounds hq'
    have ph : p < q := by unfold p; omega
    by_cases hc : ∃ j ≤ q, shortcut^[j] (shortcut^[t] n) ≤ 2^p
    · let j := Nat.find hc
      have hj : j ≤ q := (Nat.find_spec hc).1
      have hz : shortcut^[j] (shortcut^[t] n) ≤ 2^p := (Nat.find_spec hc).2
      have hp : ∀ i < j, 2^p < shortcut^[i] (shortcut^[t] n) :=
        fun i hi => lt_of_not_ge fun h => Nat.find_min hc hi ⟨by omega,h⟩
      obtain ⟨s',ha'⟩ := near_advance_wide hq'' (by unfold p; omega) ph ha hj hp
      rw [← Function.iterate_add_apply, Nat.add_comm j t] at hz ha'
      by_cases hnext : P.liftRank R < p
      · have he : p = Adaptive.nextRank (P.stage R) q := by unfold p at *; omega
        have ht'' : Adaptive.Ready (P.stage R) r p (t+j) := by
          rw [he]
          apply Adaptive.advance hq' ht _ hj
          have hle : P.stage R ≤ P.liftRank R := by omega
          omega
        exact ih p ph hnext (by omega) ht'' hz ha'
      · have he : p = P.liftRank R := by unfold p at *; omega
        rw [he] at hz ha'
        have hv : shortcut^[t+j] n ∈ lowerBad P R (P.liftRank R) := by
          refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,hz⟩,fun i hi => ?_⟩
          · exact (Nat.two_pow_pos R).trans (hm (t+j) (by omega))
          rw [← Function.iterate_add_apply]
          exact hm _ (by omega)
        exact mem_union_right _ (mem_biUnion.mpr ⟨t+j, mem_range.mpr (by omega),
          mem_biUnion.mpr ⟨_,hv,mem_filter.mpr ⟨hn,s',ha'⟩⟩⟩)
    · have hb : 2^p < shortcut^[q] (shortcut^[t] n) :=
        lt_of_not_ge fun h => hc ⟨q,le_rfl,h⟩
      have hv : shortcut^[t] n ∈ Adaptive.blocked (P.stage R) q := by
        refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,hu⟩,?_⟩
        · exact (Nat.two_pow_pos R).trans (hm t (by omega))
        exact (Nat.pow_le_pow_right (by decide : 0<2) (le_max_right _ _)).trans_lt hb
      exact mem_union_left _ (mem_biUnion.mpr ⟨q,mem_Ioc.mpr ⟨hq',hr⟩,
        mem_biUnion.mpr ⟨t,mem_range.mpr (by omega),
          mem_biUnion.mpr ⟨_,hv,mem_filter.mpr ⟨hn,s,ha⟩⟩⟩⟩)

end Collatz.Barrier.Plan
