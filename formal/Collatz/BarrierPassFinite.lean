import Collatz.BarrierPassCompare
import Collatz.PassageBase

/-!
# Finite descent with a short obstruction estimate

The constants are normalized to the previous passage bound at rank
`stage R`, times a polynomial in R. This keeps the digit transfer
independent of both the short schedule and its counting details.
-/

namespace Collatz.Barrier.Fast

open Finset Collatz.Descent
open scoped Classical

private theorem successor {R x : ℕ} (hR : 10000000 ≤ R) (hx : liftRank R ≤ x) :
    missed (x+1) R ⊆ missed x R ∪ (Adaptive.exceptions (x+1) (stage R) ∪
      landingCover (x+1) (liftRank R) (lowerBad R (liftRank R))) := by
  intro n hn
  obtain ⟨ht,hm⟩ := mem_filter.mp hn
  obtain ⟨hl,hu⟩ := mem_Icc.mp ht
  by_cases hh : n ≤ 2^x
  · exact mem_union_left _ (mem_filter.mpr
      ⟨mem_Icc.mpr ⟨hl,hh⟩,fun i hi => hm i (by omega)⟩)
  have hq : n ∈ octave (x+1) := mem_Ioc.mpr ⟨lt_of_not_ge hh,hu⟩
  exact mem_union_right _ (route hR hq hm (x+1) (by omega) le_rfl (t := 0) (s := 0)
    (Adaptive.initial _ _) hu (by simp [Near]))

noncomputable def factor (R : ℕ) (J : ℝ) : ℝ :=
  4480000 * (stage R+33:ℝ) * (1+J) * (9659067/10000000:ℝ)^stage R

private theorem step_card {R r : ℕ} (hR : 10000000 ≤ R) (hr : liftRank R ≤ r)
    {J : ℝ} (_hJ : 0 < J)
    (hb : ((lowerBad R (liftRank R)).card:ℝ) ≤
      J * 2^liftRank R * (9659067/10000000:ℝ)^stage R) :
    ((Adaptive.exceptions r (stage R)).card:ℝ) +
      ((landingCover r (liftRank R) (lowerBad R (liftRank R))).card:ℝ) ≤
    (128*r+1:ℝ) * factor R J * 2^r := by
  have hq : 8 ≤ liftRank R := by unfold liftRank; omega
  have ht : 8 ≤ stage R := by unfold stage; omega
  apply (add_le_add (Adaptive.exceptions_card ht r) (landingCover_card hq hr _)).trans
  have hc : 16 * (liftRank R + 1:ℝ) ≤ 4480000 * (stage R+33:ℝ) := by
    exact_mod_cast (show 16*(liftRank R+1) ≤ 4480000*(stage R+33) by
      unfold stage liftRank; omega)
  rw [mul_right_comm (16:ℝ)]
  have he : (2:ℝ)^liftRank R * 2^(r-liftRank R) = 2^r :=
    by rw [← pow_add,Nat.add_sub_of_le hr]
  have hw := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (128*r+1:ℝ))
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul hw hb (by positivity) (by positivity)) (by positivity))).trans_eq
  unfold factor
  rw [← he]
  ring

private theorem finite {R : ℕ} (hR : 10000000 ≤ R)
    {J : ℝ} (hJ : 0 < J) (hb : ∀ Q ≤ liftRank R, ((lowerBad R Q).card:ℝ) ≤
      J * 2^Q * (9659067/10000000:ℝ)^stage R) (x : ℕ) :
    ((missed x R).card:ℝ) ≤ 2 * (128*x+1:ℝ) * factor R J * 2^x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hx : x ≤ liftRank R
    · have hs : missed x R ⊆ lowerBad R x := by
        intro n hn
        obtain ⟨hn,hm⟩ := mem_filter.mp hn
        have hn' : 2^R < n := hm 0 (by omega)
        have hr := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
          (hn'.trans_le (mem_Icc.mp hn).2)
        exact mem_filter.mpr ⟨hn,fun i hi => hm i (by omega)⟩
      apply ((Nat.cast_le (α := ℝ) |>.mpr (card_le_card hs)).trans (hb x hx)).trans
      unfold factor
      have h₁ : 1 ≤ 2*(128*x+1:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) x]
      have h₂ : J ≤ 4480000 * (stage R + 33:ℝ) * (1+J) := by
        apply (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1)).trans
        exact le_mul_of_one_le_left (by positivity) (by
          linarith [Nat.cast_nonneg (α := ℝ) (stage R)])
      rw [mul_right_comm J]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right h₂ (by positivity)).trans
          (le_mul_of_one_le_left (by positivity) h₁)) (by positivity)
    cases x with
    | zero => omega
    | succ x =>
      have hs := (card_le_card (successor (x := x) hR (by omega))).trans
        ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
      apply (Nat.cast_le (α := ℝ) |>.mpr hs).trans
      rw [Nat.cast_add,Nat.cast_add]
      apply (add_le_add (ih x (by omega))
        (step_card hR (show liftRank R ≤ x+1 by omega) hJ (hb _ le_rfl))).trans
      rw [Nat.cast_succ,pow_succ]
      have hm : 0 ≤ factor R J * 2^x := by unfold factor; positivity
      linarith only [hm]

open Collatz.Passage

/-- Normalization to the original base estimate with an empty landing set. -/
theorem avg_base (h : Rate) :
    ∃ K : ℝ, 0 < K ∧ ∀ R ≥ 10000000, ∀ x N : ℕ, 2^R ≤ N → N ≤ 2^x →
      avg N (loss R ∅ (128*x)) ≤
        (1+K*(R+1:ℝ)^4) * base x (stage R) ∅ := by
  obtain ⟨K,hK,hb⟩ := lowerBad_card h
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
  have hs : (range N).filter (fun n => 0 < n ∧ Rejected R ∅ (128*x) n) ⊆ missed y R := by
    intro n hn
    obtain ⟨hn,hp,hm⟩ := mem_filter.mp hn
    have hh' : Descent.Avoids R (128*x) n := by simpa [rejected_iff] using hm
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp,(mem_range.mp hn).le.trans hy⟩,
      fun i hi => hh' i (by omega)⟩
  have hf := finite hR hJ (fun Q hQ =>
    (hb R hR Q hQ).trans (mul_le_mul_of_nonneg_left (stage_lower R) (by positivity))) y
  have hp : (0:ℝ) < N := Nat.cast_pos.mpr hN
  unfold avg loss
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  apply (div_le_iff₀ hp).mpr
  apply ((Nat.cast_le (α := ℝ) |>.mpr (card_le_card hs)).trans hf).trans
  calc
    _ ≤ 2 * (128*x+1:ℝ) * factor R J * (2*N) := by
      have : 0 ≤ factor R J := by unfold factor; positivity
      gcongr
    _ = _ := by
      unfold factor J base
      rw [card_empty,Nat.cast_zero,zero_div, add_zero]
      ring

end Collatz.Barrier.Fast
