import Collatz.BarrierPassCover
import Collatz.AdaptiveCover

/-!
# An earlier stop for the adaptive schedule

Use the original schedule with parameter R + R/1950, but stop as
soon as the path reaches rank R + R/1750. This leaves 24R steps
for the short barrier argument within the original 128-step budget.
-/

namespace Collatz.Barrier.Fast

open Finset Collatz.Descent
open scoped Classical

def stage (R : ℕ) : ℕ := R + R/1950

private theorem reserve {R q r t i : ℕ} (hq : liftRank R < q)
    (h : Adaptive.Reserve (stage R) r q t i) : t + q + 24*R ≤ 128*r := by
  obtain ⟨_,hi,ht,hz⟩ := h
  have hm : 25 ≤ i := by
    by_contra! hs
    have he : 300000 * (9:ℕ)^(128-i) ≤ 8 * 10^(128-i) := by
      obtain ⟨m,h⟩ := Nat.exists_eq_add_of_le (show 104 ≤ 128-i by omega)
      rw [h,pow_add,pow_add,← mul_assoc,← mul_assoc]
      exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _)
    have hu := (Nat.mul_le_mul_right (q-stage R) he).trans hz
    rw [mul_comm 300000, mul_assoc] at hu
    have hh := Nat.le_of_mul_le_mul_left hu (by positivity)
    unfold liftRank at hq
    unfold stage at hh
    omega
  have hu := Nat.mul_le_mul_right (stage R) hm
  unfold liftRank at hq
  unfold stage at ht hu
  omega

private theorem extra {R q r t : ℕ} (hq : liftRank R < q)
    (h : Adaptive.Ready (stage R) r q t) : t + q + 24*R ≤ 128*r := by
  rcases h with ht | ⟨i,hi⟩
  · unfold liftRank at hq
    omega
  exact reserve hq hi

theorem route {R r n : ℕ} (hR : 10000000 ≤ R) (hn : n ∈ octave r)
    (hm : Descent.Avoids R (128*r) n) (q : ℕ) (hq : liftRank R < q) (hr : q ≤ r)
    {t s : ℕ} (ht : Adaptive.Ready (stage R) r q t) (hu : shortcut^[t] n ≤ 2^q)
    (ha : Near q n t (shortcut^[t] n) s) :
    n ∈ Adaptive.exceptions r (stage R) ∪
        landingCover r (liftRank R) (lowerBad R (liftRank R)) := by
  induction q using Nat.strong_induction_on generalizing t s with
  | h q ih =>
    have hq' : stage R < q := by unfold stage; unfold liftRank at hq; omega
    have hq'' : 8 ≤ q := by unfold stage at hq'; omega
    have ht' := extra hq ht
    let p := max (liftRank R) (Adaptive.nextRank (stage R) q)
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
      by_cases hnext : liftRank R < p
      · have he : p = Adaptive.nextRank (stage R) q := by unfold p at *; omega
        have ht'' : Adaptive.Ready (stage R) r p (t+j) := by
          rw [he]
          apply Adaptive.advance hq' ht _ hj
          have hle : stage R ≤ liftRank R := by unfold stage liftRank; omega
          omega
        exact ih p ph hnext (by omega) ht'' hz ha'
      · have he : p = liftRank R := by unfold p at *; omega
        rw [he] at hz ha'
        have hv : shortcut^[t+j] n ∈ lowerBad R (liftRank R) := by
          refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,hz⟩,fun i hi => ?_⟩
          · exact (Nat.two_pow_pos R).trans (hm (t+j) (by omega))
          rw [← Function.iterate_add_apply]
          exact hm _ (by omega)
        exact mem_union_right _ (mem_biUnion.mpr ⟨t+j, mem_range.mpr (by omega),
          mem_biUnion.mpr ⟨_,hv,mem_filter.mpr ⟨hn,s',ha'⟩⟩⟩)
    · have hb : 2^p < shortcut^[q] (shortcut^[t] n) :=
        lt_of_not_ge fun h => hc ⟨q,le_rfl,h⟩
      have hv : shortcut^[t] n ∈ Adaptive.blocked (stage R) q := by
        refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,hu⟩,?_⟩
        · exact (Nat.two_pow_pos R).trans (hm t (by omega))
        exact (Nat.pow_le_pow_right (by decide : 0<2) (le_max_right _ _)).trans_lt hb
      exact mem_union_left _ (mem_biUnion.mpr ⟨q,mem_Ioc.mpr ⟨hq',hr⟩,
        mem_biUnion.mpr ⟨t,mem_range.mpr (by omega),
          mem_biUnion.mpr ⟨_,hv,mem_filter.mpr ⟨hn,s,ha⟩⟩⟩⟩)

end Collatz.Barrier.Fast
