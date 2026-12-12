import Collatz.DescentTransport
import Mathlib.Data.Finset.Union

/-!
# First-passage schedule

A missed deadline implies a bad rank. Track a reconstruction interval
for the original start at every change of rank.
-/

namespace Collatz.Descent

open Finset

private theorem obstruction {R r n : ℕ} (hR : 8 ≤ R) (h : Avoids R (128*r) n)
    (q : ℕ) (hm : q ≤ r) {t s : ℕ} (ht : t + 128*q ≤ 128*r)
    (hu : shortcut^[t] n ≤ 2^q) (ha : Near q n t (shortcut^[t] n) s) :
    ∃ p ∈ Icc R r, ∃ i ∈ range (128*r+1),
      ∃ v ∈ badRank p, ∃ e : ℕ, Near p n i v e := by
  classical
  induction q using Nat.strong_induction_on generalizing t s with
  | h q ih =>
    have hv := h t (by omega)
    have hq : R < q := by
      by_contra! hle
      exact hv.not_ge (hu.trans (Nat.pow_le_pow_right (by decide) hle))
    by_cases hc : ∃ j ≤ q, shortcut^[j] (shortcut^[t] n) ≤ 2^(lowerRank q)
    · let j := Nat.find hc
      have hj : j ≤ q := (Nat.find_spec hc).1
      have hz : shortcut^[j] (shortcut^[t] n) ≤ 2^(lowerRank q) := (Nat.find_spec hc).2
      have hp : ∀ i < j, 2^(lowerRank q) < shortcut^[i] (shortcut^[t] n) := by
        intro i hi
        by_contra! hi'
        exact Nat.find_min hc hi ⟨(Nat.le_of_lt hi).trans hj, hi'⟩
      obtain ⟨s', ha'⟩ := near_advance (by omega : 8 ≤ q) ha hj hp
      have he : shortcut^[j] (shortcut^[t] n) = shortcut^[t+j] n := by
        rw [Nat.add_comm t, Function.iterate_add_apply]
      rw [he] at ha' hz
      have hl := lowerRank_lt (by omega : 0 < q)
      have cost := rank_cost q
      exact ih (lowerRank q) hl (by omega) (t := t+j) (s := s') (by omega) hz ha'
    · exact ⟨q, mem_Icc.mpr ⟨hq.le, hm⟩, t, mem_range.mpr (by omega),
        shortcut^[t] n, mem_filter.mpr ⟨mem_Icc.mpr ⟨(Nat.zero_le _).trans_lt hv, hu⟩,
        lt_of_not_ge (fun hz => hc ⟨q, le_rfl, hz⟩)⟩, s, ha⟩

noncomputable def atRank (r q : ℕ) : Finset ℕ :=
  (range (128*r+1)).biUnion fun t => (badRank q).biUnion (fiber r q t)

noncomputable def cover (r R : ℕ) : Finset ℕ :=
  (Icc R r).biUnion (atRank r)

theorem mem_cover {R r n : ℕ} (hR : 8 ≤ R) (hn : n ∈ octave r)
    (h : Avoids R (128*r) n) : n ∈ cover r R := by
  classical
  have hr : Near r n 0 (shortcut^[0] n) 0 := by simp [Near]
  obtain ⟨p, hp, t, ht, v, hv, hs⟩ :=
    obstruction hR h r le_rfl (t := 0) (by simp) (mem_Ioc.mp hn).2 hr
  exact mem_biUnion.mpr ⟨p, hp, mem_biUnion.mpr ⟨t, ht,
    mem_biUnion.mpr ⟨v, hv, mem_filter.mpr ⟨hn, hs⟩⟩⟩⟩

end Collatz.Descent
