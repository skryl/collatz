import Collatz.PacedMotion

/-!
# An affine contraction for the short stages

At each step the excess over R decreases by a fixed fraction
and a fixed amount. Adding a multiple of that fixed amount to the
excess makes the recurrence multiplicative.
-/

namespace Collatz.Barrier.Plan.Paced

open Finset Function Collatz.Descent
open scoped Classical

variable (c : Budget)

noncomputable def band (R Q q : ℕ) : Finset ℕ :=
  (Icc q Q).biUnion fun r =>
    (range (c.B*R+1)).biUnion fun t =>
      (blocked (motion c R) q).biUnion (fiber r (q-1) t)

noncomputable def defects (R Q : ℕ) : Finset ℕ :=
  (Ioc R Q).biUnion (band c R Q)

private theorem shrink (R q p : ℕ) (hR : 10000000 ≤ R) (hp : R < p)
    (he : p = q-(motion c R).drop q) :
    c.mode.pace*(p-R+reserve c.mode c.w R) ≤ (c.mode.pace-1)*(q-R+reserve c.mode c.w R) := by
  have hh : R < q := hp.trans_le (by rw [he]; exact Nat.sub_le _ _)
  simp only [motion,min_eq_right hh.le] at he
  unfold reserve
  have := Nat.zero_le (R / c.w)
  cases em : c.mode <;> simp only [em,Mode.divisor,Mode.pace,Mode.bonus] at he ⊢ <;> omega

private theorem contract {R q p b : ℕ} (hR : 10000000 ≤ R) (hp : R < p)
    (he : p = q-(motion c R).drop q)
    (hg : (c.mode.pace-1)^(b+1)*(q-R+reserve c.mode c.w R) ≤ c.mode.pace^(b+1)*reserve c.mode c.w R) :
    (c.mode.pace-1)^b*(p-R+reserve c.mode c.w R) ≤ c.mode.pace^b*reserve c.mode c.w R := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < c.mode.pace by cases c.mode <;> decide)
  rw [pow_succ, pow_succ] at hg
  linarith only [hg, Nat.mul_le_mul_left ((c.mode.pace-1)^b) (shrink c R q p hR hp he)]

private theorem covers {q Q R b : ℕ} (hq : R < q) (hu : q ≤ Q) :
    q + c.mode.scale q / c.mode.extra ≤ c.mode.cost (b+1) R q Q := by
  cases c.mode <;> simp only [Mode.cost,Mode.scale,Mode.extra,Nat.succ_mul b] <;> omega

private theorem next_cost {q Q R p b : ℕ} (hR : 10000000 ≤ R) (hp : R < p)
    (he : p = q-(motion c R).drop q) (hu : q ≤ Q) :
    q + c.mode.scale q / c.mode.extra + c.mode.cost b R p Q ≤
      c.mode.cost (b+1) R q Q := by
  have h := shrink c R q p hR hp he
  cases em : c.mode <;>
    simp only [em,Mode.cost,Mode.scale,Mode.extra,Mode.pace,Nat.succ_mul b] at h ⊢ <;> omega

private theorem track {R Q n r : ℕ}
    (hR : 10000000 ≤ R) (hn : n ∈ octave r) (hr : r ≤ Q)
    (hm : Descent.Avoids R (c.B*R) n) (b : ℕ) {q t s : ℕ}
    (hq : R < q) (hu : q ≤ r)
    (ht : t + c.mode.cost b R q Q ≤ c.B*R) (hg : (c.mode.pace-1)^b*(q-R+reserve c.mode c.w R) ≤ c.mode.pace^b*reserve c.mode c.w R)
    (hv : shortcut^[t] n ≤ 2^q) (ha : Near (q-1) n t (shortcut^[t] n) s) :
    n ∈ defects c R Q := by
  induction b generalizing q t s with
  | zero => simp only [pow_zero, one_mul] at hg; omega
  | succ b ih =>
    have h₁ := covers c (b := b) hq (hu.trans hr)
    let p := q-(motion c R).drop q
    have hpq : p ≤ q := Nat.sub_le _ _
    by_cases hc : ∃ j ≤ q+c.mode.scale q/c.mode.extra, shortcut^[j] (shortcut^[t] n) ≤ 2^p
    · let j := Nat.find hc
      have hj : j ≤ q+c.mode.scale q/c.mode.extra := (Nat.find_spec hc).1
      have hj' : shortcut^[j] (shortcut^[t] n) ≤ 2^p := (Nat.find_spec hc).2
      have hp : ∀ i < j, 2^p < shortcut^[i] (shortcut^[t] n) :=
        fun i hi => lt_of_not_ge fun h => Nat.find_min hc hi ⟨by omega, h⟩
      obtain ⟨s', ha'⟩ := Plan.advance (motion c R) (p := p) (by omega) rfl hj hp ha
      rw [← iterate_add_apply, Nat.add_comm j t] at hj' ha'
      have hl : R < p := by
        exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
          ((hm (t+j) (by omega)).trans_le hj')
      have hc' := next_cost c (b := b) hR hl rfl (hu.trans hr)
      exact ih hl (by omega) (by omega) (contract c hR hl rfl hg) hj' ha'
    · have hb : shortcut^[t] n ∈ blocked (motion c R) q := by
        refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, hv⟩, ?_⟩
        · exact (Nat.pow_pos (by decide : 0 < 2) (n := R)).trans (hm t (by omega))
        · exact fun j hj => lt_of_not_ge fun h => hc ⟨j,hj,h⟩
      exact mem_biUnion.mpr ⟨q, mem_Ioc.mpr ⟨hq,hu.trans hr⟩,
        mem_biUnion.mpr ⟨r, mem_Icc.mpr ⟨hu,hr⟩,
          mem_biUnion.mpr ⟨t, mem_range.mpr (by omega),
            mem_biUnion.mpr ⟨shortcut^[t] n, hb, mem_filter.mpr ⟨hn, s, ha⟩⟩⟩⟩⟩

theorem defects_cover {R Q : ℕ} (hR : 10000000 ≤ R) (hQ : Q ≤ c.floorRank R) :
    (Icc 1 (2^Q)).filter (Descent.Avoids R (c.B*R)) ⊆ defects c R Q := by
  intro n hn
  obtain ⟨h₁,hm⟩ := mem_filter.mp hn
  have hn := (mem_Icc.mp h₁).2
  have hex : ∃ i : ℕ, n ≤ 2^i := ⟨Q,hn⟩
  let r := Nat.find hex
  have hr : r ≤ Q := Nat.find_min' hex hn
  have hu : n ≤ 2^r := Nat.find_spec hex
  have hl : R < r := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    ((hm 0 (by omega)).trans_le hu)
  have hx : n ∈ octave r := mem_Ioc.mpr
    ⟨lt_of_not_ge (Nat.find_min hex (by change r-1 < r; omega)),hu⟩
  have htime : c.mode.cost c.b R r Q ≤ c.mode.cost c.b R Q Q := by
    cases c.mode <;> simp only [Mode.cost] <;> omega
  refine track c hR hx hr hm c.b (t := 0) (s := 0) hl le_rfl
    (by rw [zero_add]; exact htime.trans (c.time R hR Q hQ)) ?_
    hu (by simp [Near])
  apply le_trans _ (c.starts R hR)
  apply Nat.mul_le_mul_left
  unfold Budget.floorRank at hQ
  omega

end Collatz.Barrier.Plan.Paced
