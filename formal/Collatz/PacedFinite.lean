import Collatz.PacedLedger

/-!
# Finite descent on the shorter clock

The same exceptional sets cover the adaptive route. Only the proof of
the remaining time budget changes, so the original counting factors
continue to apply.
-/

namespace Collatz.Barrier.Plan.Paced

open Finset Collatz.Descent
open scoped Classical

variable (P : Scheme) (C : ℕ)

structure Setup : Prop where
  clock : Funding P C
  absorb : ∀ R : ℕ, P.localBase^R ≤ (9659067/10000000:ℝ)^P.stage R
  shift : ∀ R : ℕ, (9659067/10000000:ℝ)^P.stage R ≤ 2 * P.base^R

private theorem route (hen : Funding P C) {R r n : ℕ} (hR : 10000000 ≤ R) (hn : n ∈ octave r)
    (hm : Descent.Avoids R (C*r) n) (q : ℕ) (hq : P.liftRank R < q) (hr : q ≤ r)
    {t s : ℕ} (ht : Ready (P.stage R) r q t) (hu : shortcut^[t] n ≤ 2^q)
    (ha : Near q n t (shortcut^[t] n) s) :
    n ∈ Adaptive.exceptions r (P.stage R) ∪
        landingCover r (P.liftRank R) (lowerBad P R (P.liftRank R)) := by
  induction q using Nat.strong_induction_on generalizing t s with
  | h q ih =>
    obtain ⟨hlR,huR,_,_⟩ := P.scales R
    have hq' : P.stage R < q := by omega
    have hq'' : 8 ≤ q := by omega
    have ht' := hen.reserve hq hr ht
    have hh : C*r ≤ 128*r := Nat.mul_le_mul_right r hen.hi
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
        have ht'' : Ready (P.stage R) r p (t+j) := by
          rw [he]
          exact advance hq' ht hj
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


noncomputable def missed (r R : ℕ) : Finset ℕ :=
  (Icc 1 (2^r)).filter (Descent.Avoids R (C*r))

private theorem successor (hc : Setup P C) {R x : ℕ} (hR : 10000000 ≤ R) (hx : P.liftRank R ≤ x) :
    missed C (x+1) R ⊆ missed C x R ∪ (Adaptive.exceptions (x+1) (P.stage R) ∪
      landingCover (x+1) (P.liftRank R) (lowerBad P R (P.liftRank R))) := by
  intro n hn
  obtain ⟨ht,hm⟩ := mem_filter.mp hn
  obtain ⟨hl,hu⟩ := mem_Icc.mp ht
  by_cases hh : n ≤ 2^x
  · exact mem_union_left _ (mem_filter.mpr
      ⟨mem_Icc.mpr ⟨hl,hh⟩,fun i hi => hm i (hi.trans (Nat.mul_le_mul_left C (by omega)))⟩)
  have hq : n ∈ octave (x+1) := mem_Ioc.mpr ⟨lt_of_not_ge hh,hu⟩
  exact mem_union_right _ (route P C hc.clock hR hq hm (x+1) (by omega) le_rfl (t := 0) (s := 0)
    (initial _ _) hu (by simp [Near]))

private theorem finite (hc : Setup P C) {R : ℕ} (hR : 10000000 ≤ R)
    {J : ℝ} (hJ : 0 < J) (hb : ∀ Q ≤ P.liftRank R, ((lowerBad P R Q).card:ℝ) ≤
      J * 2^Q * (9659067/10000000:ℝ)^P.stage R) (x : ℕ) :
    ((missed C x R).card:ℝ) ≤ 2 * (128*x+1:ℝ) * factor P R J * 2^x := by
  have htQ := hc.clock.start R
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hx : x ≤ P.liftRank R
    · have hs : missed C x R ⊆ lowerBad P R x := by
        intro n hn
        obtain ⟨hn,hm⟩ := mem_filter.mp hn
        have hn' : 2^R < n := hm 0 (by omega)
        have hr := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
          (hn'.trans_le (mem_Icc.mp hn).2)
        exact mem_filter.mpr ⟨hn,fun i hi => hm i (hi.trans (htQ.trans (Nat.mul_le_mul_left C hr.le)))⟩
      apply ((Nat.cast_le (α := ℝ) |>.mpr (card_le_card hs)).trans (hb x hx)).trans
      unfold factor
      have h₁ : 1 ≤ 2*(128*x+1:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) x]
      have h₂ : J ≤ 4480000 * (P.stage R + 33:ℝ) * (1+J) := by
        apply (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1)).trans
        exact le_mul_of_one_le_left (by positivity) (by
          linarith [Nat.cast_nonneg (α := ℝ) (P.stage R)])
      rw [mul_right_comm J]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right h₂ (by positivity)).trans
          (le_mul_of_one_le_left (by positivity) h₁)) (by positivity)
    cases x with
    | zero => omega
    | succ x =>
      have hs := (card_le_card (successor P C hc (x := x) hR (by omega))).trans
        ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
      apply (Nat.cast_le (α := ℝ) |>.mpr hs).trans
      rw [Nat.cast_add,Nat.cast_add]
      apply (add_le_add (ih x (by omega))
        (step_card P hR (show P.liftRank R ≤ x+1 by omega) hJ (hb _ le_rfl))).trans
      rw [Nat.cast_succ,pow_succ]
      have hm : 0 ≤ factor P R J * 2^x := by unfold factor; positivity
      linarith only [hm]

open Collatz.Passage

/-- A uniform estimate for the reserve below the lifted rank. The
choice of stages establishing it may depend on the final target. -/
def Local : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ R ≥ 10000000, ∀ Q ≤ P.liftRank R,
    ((lowerBad P R Q).card : ℝ) ≤ K * (R+1:ℝ)^4 * (2:ℝ)^Q * P.localBase^R

/-- Normalization to the original base estimate with an empty landing set. -/
theorem avg_base (hc : Setup P C) (h : Local P) :
    ∃ K : ℝ, 0 < K ∧ ∀ R ≥ 10000000, ∀ x N : ℕ, 2^R ≤ N → N ≤ 2^x →
      avg N (loss R ∅ (C*x)) ≤
        (1+K*(R+1:ℝ)^4) * base x (P.stage R) ∅ := by
  obtain ⟨K,hK,hb⟩ := h
  refine ⟨K,hK,?_⟩
  intro R hR x N hl hu
  let J := K*(R+1:ℝ)^4
  have hJ : 0 < J := by unfold J; positivity
  have hN : 0 < N := (Nat.two_pow_pos _).trans_le hl
  have he : ∃ i : ℕ, N ≤ 2^i := ⟨x,hu⟩
  let y := Nat.find he
  have hy : N ≤ 2^y := Nat.find_spec he
  have hx : y ≤ x := Nat.find_min' he hu
  have hr := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (hl.trans hy)
  have hh : (2:ℝ)^y ≤ 2*N := by
    have hi : (2:ℕ)^(y-1) < N := lt_of_not_ge (Nat.find_min he (show y-1 < y by omega))
    have hi' : (2:ℕ)^y ≤ 2*N := by
      exact (by rw [← Nat.sub_add_cancel (by omega : 1 ≤ y),pow_succ']
                exact Nat.mul_le_mul_left _ hi.le)
    exact_mod_cast hi'
  have hs : (range N).filter (fun n => 0 < n ∧ Rejected R ∅ (C*x) n) ⊆ missed C y R := by
    intro n hn
    obtain ⟨hn,hp,hm⟩ := mem_filter.mp hn
    have hh' : Descent.Avoids R (C*x) n := by simpa [rejected_iff] using hm
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp,(mem_range.mp hn).le.trans hy⟩,
      fun i hi => hh' i (hi.trans (Nat.mul_le_mul_left C hx))⟩
  have hf := finite P C hc hR hJ (fun Q hQ =>
    (hb R hR Q hQ).trans (mul_le_mul_of_nonneg_left (hc.absorb R) (by positivity))) y
  have hp : (0:ℝ) < N := Nat.cast_pos.mpr hN
  unfold avg loss
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  apply (div_le_iff₀ hp).mpr
  apply ((Nat.cast_le (α := ℝ) |>.mpr (card_le_card hs)).trans hf).trans
  calc
    _ ≤ 2 * (128*x+1:ℝ) * factor P R J * (2*N) := by
      have : 0 ≤ factor P R J := by unfold factor; positivity
      gcongr
    _ = _ := by
      unfold factor J base
      rw [card_empty,Nat.cast_zero,zero_div, add_zero]
      ring

end Collatz.Barrier.Plan.Paced
