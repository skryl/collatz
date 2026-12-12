import Collatz.TraceCriterion
import Collatz.TraceEnvelope
import Collatz.TraceSum

/-!
# The finite trace criterion is necessary as well as sufficient

For the reverse implication we may choose a test from the envelope of
finite chains. This is a freedom in the existential criterion. It does
not establish a rate for any particular periodic or truncated inverse law.
-/

namespace Collatz.Trace

theorem packed_of_chain (hc : Conjecture) {A : Finset ℕ} (h : Chain A) : Packed A := by
  intro n hn S hs hr
  exact octave_pack_strong n S hr (chain_inj hc hn (h.mono hs) hr)

/-- Arbitrarily small ratios are possible at all sufficiently large
eligible targets if every positive orbit terminates. -/
theorem small_tests_of_conjecture (hc : Conjecture) {ε : ℝ} (he : 0 < ε) :
    ∃ Y : ℕ, ∀ M > Y, Valid M → ∃ P : Test M, P.ratio M M < ε := by
  obtain ⟨N, htail⟩ := uniform_reciprocal_tail he
  obtain ⟨Y, hY⟩ := ancestors_escape hc N
  refine ⟨Y + 1, ?_⟩
  intro M hM hv
  obtain ⟨P, A, ha, hp, hsum⟩ := envelope_test hc (by omega : 1 < M) hv
  exact ⟨P, hsum.trans_lt (htail A (packed_of_chain hc ha)
    (fun x hx => hY M (by omega) x (ha.1 x hx) (hp x hx)))⟩

theorem intervalBound_of_conjecture (hc : Conjecture) (B : ℕ) : IntervalBound B := by
  intro d hd
  obtain ⟨Y, hY⟩ := small_tests_of_conjecture hc (show (0:ℝ) < 1/d by positivity)
  refine ⟨Y + B + d + 1, by omega, by omega, ?_⟩
  intro M hl _ hv
  exact hY M (by omega) hv

/-- Explicit quantifiers on the finite tests. The constant comparison
is uniform above one verified floor. The smaller ratios are tested only
on an unbounded sequence of whole multiplicative intervals. -/
theorem trace_criterion_iff :
    (∃ B : ℕ, Base B ∧ PeakBound B ∧ IntervalBound B) ↔ Conjecture := by
  constructor
  · rintro ⟨B, hb, hpeak, hint⟩
    exact conjecture_of_intervals hb hpeak hint
  · intro hc
    obtain ⟨B, hb⟩ := small_tests_of_conjecture hc (show (0:ℝ) < 3/64 by norm_num)
    exact ⟨B, fun x hx _ => hc x hx, hb, intervalBound_of_conjecture hc B⟩

end Collatz.Trace
