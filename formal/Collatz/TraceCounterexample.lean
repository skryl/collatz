import Collatz.TraceFlow
import Collatz.TracePath

/-!
# A convergent record which rules out the square test

The starting value is term 89 of OEIS A006884
(https://oeis.org/A006884/b006884.txt). The kernel checks every edge
and the upper bound on the states before the exhibited high value.
No record-list completeness or record-maximality claim is needed.
-/

namespace Collatz.Trace

/-- A positive odd start with a large excursion. -/
def excursionStart : ℕ := 1980976057694848447

/-- The odd state after 291 accelerated steps. -/
def excursionPeak : ℕ := 21341555774064377843388625764754912673

private local instance validDecidable (x : ℕ) : Decidable (Valid x) := by
  unfold Valid
  infer_instance

/-- The bitwise xor of n and n−1 identifies the trailing zero count.
It only proposes an exponent. The check verifies the factorization. -/
private def scan (M z : ℕ) : ℕ → ℕ → Bool
  | 0, x => decide (x ≤ M ∧ Valid x ∧ x = z)
  | j + 1, x =>
    let a := Nat.log2 ((3 * x + 1) ^^^ (3 * x))
    let y := (3 * x + 1) / 2 ^ a
    decide (x ≤ M ∧ Valid x ∧ 0 < a ∧ 3 * x + 1 = 2 ^ a * y) && scan M z j y

set_option maxRecDepth 6000 in
private theorem scan_peak : scan excursionPeak excursionPeak 291 excursionStart = true := by
  decide +kernel

set_option maxRecDepth 6000 in
private theorem scan_home : scan excursionPeak 1 256 excursionPeak = true := by
  decide +kernel

/-- Supply an arbitrary valid continuation beyond a checked segment. -/
private theorem continuation {x : ℕ} (hx : Valid x) :
    ∃ p : ℕ → ℕ, p 0 = x ∧ (∀ i, Valid (p i)) ∧ ∀ i, Edge (p i) (p (i+1)) := by
  let U := {z : ℕ // Valid z}
  have h (u : U) : ∃ v : U, Edge u.1 v.1 := by
    obtain ⟨v, hv, he⟩ := valid_successor u.2.2.1
    exact ⟨⟨v, hv⟩, he⟩
  let f (u : U) := Classical.choose (h u)
  let u : U := ⟨x, hx⟩
  refine ⟨fun i => (f^[i] u).1, rfl, fun i => (f^[i] u).2, ?_⟩
  intro i
  change Edge (f^[i] u).1 (f^[i+1] u).1
  rw [Function.iterate_succ_apply']
  exact Classical.choose_spec (h _)

private theorem scan_spec {M z j x : ℕ} (hs : scan M z j x = true) :
    ∃ p : ℕ → ℕ, p 0 = x ∧ p j = z ∧ (∀ i, Valid (p i)) ∧
      (∀ i, Edge (p i) (p (i+1))) ∧ (∀ i ≤ j, p i ≤ M) ∧ (Reaches z → Reaches x) := by
  induction j generalizing x with
  | zero =>
    simp only [scan, decide_eq_true_eq] at hs
    obtain ⟨hb, hv, rfl⟩ := hs
    obtain ⟨p, hp, hv', he⟩ := continuation hv
    refine ⟨p, hp, hp, hv', he, ?_, id⟩
    intro i hi
    rwa [Nat.eq_zero_of_le_zero hi, hp]
  | succ j ih =>
    simp only [scan, Bool.and_eq_true, decide_eq_true_eq] at hs
    obtain ⟨⟨hb, hv, ha, he⟩, hs⟩ := hs
    obtain ⟨p, hp, hz, hv', he', hb', hr⟩ := ih hs
    have he₀ : Edge x (p 0) := by rw [hp]; exact ⟨_, ha, he⟩
    let q : ℕ → ℕ := fun i => Nat.casesOn i x p
    refine ⟨q, rfl, hz, ?_, ?_, ?_, ?_⟩
    · rintro (_ | i)
      · exact hv
      · exact hv' i
    · rintro (_ | i)
      · exact he₀
      · exact he' i
    · rintro (_ | i) hi
      · exact hb
      · exact hb' i (Nat.le_of_succ_le_succ hi)
    · intro h
      obtain ⟨a, _, _, hk⟩ := edge_iterate hv.2.1 he₀
      apply reaches_of_iterate (k := a + 1)
      rw [hk, hp]
      exact hr h

/-- A checked excursion past the square of the original input rules
out every square-test witness, including all choices of floor. -/
private theorem not_pass_of_scan {M u j : ℕ} (hu : 6 ≤ u) (hs : u ^ 2 < M)
    (hj : j ≤ M) (h : scan M M j u = true) : ¬ Pass M := by
  obtain ⟨p, hp, hz, hv, he, hb, _⟩ := scan_spec h
  rintro ⟨P, hP⟩
  have hc := P.pos
  have hu' : (6 : ℝ) ≤ u := by exact_mod_cast hu
  have hu₀ : 0 < (u : ℝ) := by linarith
  have hm : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hs' : (u : ℝ) ^ 2 < M := by exact_mod_cast hs
  have hr := P.short_path hj p hv he hb
  rw [hp, hz, min_eq_left ((div_le_iff₀ hu₀).mpr (by linarith)),
    Test.ratio, div_le_div_iff₀ hu₀ (mul_pos hm hc), one_mul] at hr
  have hs₁ := pow_le_pow_left₀ (mul_nonneg hm.le hc.le) hr 2
  have hs₂ := mul_le_mul_of_nonneg_left hP (sq_nonneg (u : ℝ))
  have hs₃ := mul_lt_mul_of_pos_right hs' (show 0 < (M : ℝ) * P.c ^ 2 by positivity)
  linarith only [hs₁, hs₂, hs₃]

theorem excursionPeak_valid : Valid excursionPeak := by
  unfold Valid
  decide +kernel

theorem excursionPeak_large : 2 ^ 68 < excursionPeak := by decide +kernel

theorem excursionPeak_reaches : Reaches excursionPeak := by
  obtain ⟨_, _, _, _, _, _, h⟩ := scan_spec scan_home
  exact h reaches_one

theorem excursionStart_reaches : Reaches excursionStart := by
  obtain ⟨_, _, _, _, _, _, h⟩ := scan_spec scan_peak
  exact h excursionPeak_reaches

theorem excursionPeak_not_pass : ¬ Pass excursionPeak :=
  not_pass_of_scan (by decide +kernel) (by decide +kernel) (by decide +kernel) scan_peak

theorem square_tests_impossible {B : ℕ} (hB : B < excursionPeak) :
    ¬ (∀ M > B, Valid M → Pass M) :=
  fun h => excursionPeak_not_pass (h excursionPeak hB excursionPeak_valid)

/-- A smaller instance uses the convergent orbit of 31. -/
theorem small_excursion : Reaches 31 ∧ ¬ Pass 3077 := by
  have hs : scan 3077 3077 30 31 = true := by decide +kernel
  have ht : scan 3077 1 9 3077 = true := by decide +kernel
  obtain ⟨_, _, _, _, _, _, hu⟩ := scan_spec hs
  obtain ⟨_, _, _, _, _, _, hv⟩ := scan_spec ht
  exact ⟨hu (hv reaches_one), not_pass_of_scan (by decide) (by decide) (by decide) hs⟩

end Collatz.Trace
