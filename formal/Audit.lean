import Collatz
import Lean.Util.CollectAxioms

/-!
# Verify the statement and the allowed axioms

Re-state the ordinary dynamics and quantifiers without using the project's
reachability notation. Check every declaration from the Collatz modules
and the endpoint theorem, including dependencies of imported proofs.
-/

open Lean

example : Collatz.Conjecture =
    (∀ n : ℕ, 0 < n → ∃ k : ℕ,
      (fun m : ℕ => if m % 2 = 0 then m / 2 else 3 * m + 1)^[k] n = 1) := rfl

example (n : ℕ) (hn : 0 < n) (hf : ¬ ∃ k : ℕ, collatz^[k] n = 1) :
    ∃ d N : ℕ, 0 < d ∧ ∀ X ≥ N, X ≤ d * Collatz.count Collatz.Fails X :=
  Collatz.failure_positive_density hn hf

open scoped Classical in
example {A : ℝ} (hA : 0 < A) :
    (∀ d N : ℕ, ∃ X ≥ N,
      d * ((Finset.Icc 1 X).filter (fun n =>
        ∀ i < ⌊Real.exp (A * Real.sqrt (Real.log X))⌋₊,
          ¬ ∃ k : ℕ, (fun m : ℕ => if m % 2 = 0 then m / 2 else 3 * m + 1)^[k] (n + i) = 1)).card
      < X) ↔
    (∀ n : ℕ, 0 < n → ∃ k : ℕ,
      (fun m : ℕ => if m % 2 = 0 then m / 2 else 3 * m + 1)^[k] n = 1) :=
  by
    refine Iff.trans ?_ (Collatz.critical_coverage_iff hA)
    unfold Collatz.SparseWindows
    refine forall_congr' fun d => forall_congr' fun N => exists_congr fun X => and_congr_right fun _ => ?_
    suffices h : ((Finset.Icc 1 X).filter (fun n =>
        ∀ i < ⌊Real.exp (A * Real.sqrt (Real.log X))⌋₊,
          ¬ ∃ k : ℕ, (fun m : ℕ => if m % 2 = 0 then m / 2 else 3 * m + 1)^[k] (n + i) = 1)) =
        Collatz.anchors (Collatz.Misses (Collatz.criticalWidth A X)) X by
      rw [h]; rfl
    ext n
    rw [Finset.mem_filter, Collatz.mem_anchors, Finset.mem_Icc, and_assoc]
    rfl

example :
    let C := fun m : ℕ => if m % 2 = 0 then m / 2 else 3 * m + 1
    let T := fun m : ℕ => if m % 2 = 0 then m / 2 else (3 * m + 1) / 2
    let unit := fun M : ℕ => 0 < M ∧ M % 2 = 1 ∧ M % 3 ≠ 0
    let candidate := fun M : ℕ => ∃ x : ℕ, 0 < x ∧ x ≤ 2 * M ∧ T^[M.log2] x = M
    let q := fun M : ℕ => Collatz.Trace.optimalRatio M M M
    (∃ B : ℕ, (∀ n : ℕ, 0 < n → n ≤ B → ∃ k : ℕ, C^[k] n = 1) ∧
      (∀ M > B, unit M → candidate M → q M < 3 / 64) ∧
      (∀ d : ℕ, 0 < d → ∃ R : ℕ, B < R ∧ d ≤ R ∧
        ∀ M : ℕ, R ≤ M → 2 * M ≤ 3 * R → unit M → candidate M → q M < 1 / d)) ↔
    (∀ n : ℕ, 0 < n → ∃ k : ℕ, C^[k] n = 1) :=
  Collatz.Trace.optimal_candidate_criterion_iff

open scoped Classical in
example (d : ℕ) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀,
      d * ((Finset.Icc 1 X).filter (fun n =>
        ∀ t ≤ 256 * (X.log2 + 1), X.log2 ^ 23 <
          (fun m : ℕ => if m % 2 = 0 then m / 2 else 3 * m + 1)^[t] n)).card < X :=
  Collatz.Descent.ordinaryMiss_zero_density d

open scoped Classical in
example (x R : ℕ) :
    (((Finset.Icc 1 (2^x)).filter (fun n =>
       ∀ i ≤ 128*x, 2^R < (fun m : ℕ =>
         if m % 2 = 0 then m / 2 else (3 * m + 1) / 2)^[i] n)).card : ℝ) ≤
      2112 * (128*x+1 : ℝ) * (R+33 : ℝ) * (969/1000 : ℝ)^R * 2^x := by
  have he : (Finset.Icc 1 (2^x)).filter (fun n =>
       ∀ i ≤ 128*x, 2^R < (fun m : ℕ =>
         if m % 2 = 0 then m / 2 else (3 * m + 1) / 2)^[i] n) = Collatz.Descent.missed x R := by
    ext
    rw [Collatz.Descent.missed, Finset.mem_filter, Finset.mem_filter]
    rfl
  rw [he]
  exact Collatz.Descent.missed_card x R

open scoped Classical in
example :
    ∃ K : ℝ, 0 < K ∧ ∀ B > 0, ∀ X : ℕ,
      (((Finset.Icc 1 X).filter (fun n =>
        ∀ t ≤ 256 * (X.log2 + 1), B <
          (fun m : ℕ => if m % 2 = 0 then m / 2 else 3 * m + 1)^[t] n)).card : ℝ) *
        (B:ℝ)^(9/200:ℝ) ≤ K * X :=
  Collatz.Passage.ordinary_nine_two_hundredths

open scoped Classical in
example (c : ℝ) (hc : 1 < c) :
    let T := fun m : ℕ => if m % 2 = 0 then m / 2 else (3*m+1)/2
    ∃ K : ℝ, 0 < K ∧ ∀ R ≥ 8, ∀ X ≥ 2^R, ∀ A : Finset ℕ,
      (((Finset.Icc 1 X).filter (fun n =>
        ∀ i ≤ 128*(X.log2+1), T^[i] n ≤ 2^R ∧ (∀ j < i, 2^R < T^[j] n) →
          T^[i] n ∈ A)).card : ℝ) ≤
        K * X * c^R * ((969/1000:ℝ)^R + A.card / (2:ℝ)^R) :=
  by
    intro T
    obtain ⟨K,hK,h⟩ := Collatz.Passage.uniform_landing c hc
    refine ⟨K,hK,?_⟩
    intro R hR X hX A
    have he : ((Finset.Icc 1 X).filter (fun n =>
        ∀ i ≤ 128*(X.log2+1), T^[i] n ≤ 2^R ∧ (∀ j < i, 2^R < T^[j] n) →
          T^[i] n ∈ A)) =
        (Finset.Icc 1 X).filter (Collatz.Descent.Rejected R A (128*(X.log2+1))) := by
      ext
      rw [Finset.mem_filter, Finset.mem_filter]
      rfl
    rw [he]
    exact h R hR X hX A

open Filter Topology in
open scoped Classical in
example :
    let C := fun m : ℕ => if m % 2 = 0 then m / 2 else 3*m+1
    ∃ h : ℝ, 0 < h ∧ h ≤ 1 ∧
      (h = 1 ↔ ∀ n : ℕ, 0 < n → ∃ k : ℕ, C^[k] n = 1) ∧
      Tendsto (fun X : ℕ =>
        (((Finset.Icc 1 X).filter (fun n => ∃ k : ℕ, C^[k] n = 1)).card : ℝ)/X)
        atTop (𝓝 h) ∧
      ∀ D : ℕ → ℕ, (∀ X, 1 ≤ D X) →
        Tendsto (fun X => ((D X).log2 : ℝ) / Real.sqrt X.log2) atTop (𝓝 0) →
        Tendsto (fun X : ℕ => (((Finset.Icc 1 X).filter (fun n =>
          ∀ i < D X, ¬ ∃ k : ℕ, C^[k] (n+i) = 1)).card : ℝ)/X) atTop (𝓝 (1-h)) := by
  intro C
  obtain ⟨h,hp,hu,he,hc,hw⟩ := Collatz.Mean.subcritical_coverage
  refine ⟨h,hp,hu,he,?_,?_⟩
  · have ha (X : ℕ) : ((Finset.Icc 1 X).filter (fun n => ∃ k : ℕ, C^[k] n = 1)) =
        Collatz.anchors Collatz.Reaches X := by
      ext n
      rw [Finset.mem_filter, Collatz.mem_anchors, Finset.mem_Icc, and_assoc]
      rfl
    simp only [ha]
    exact hc
  · intro D hd hs
    have ha (X : ℕ) : ((Finset.Icc 1 X).filter (fun n =>
        ∀ i < D X, ¬ ∃ k : ℕ, C^[k] (n+i) = 1)) =
        Collatz.anchors (Collatz.Misses (D X)) X := by
      ext n
      rw [Finset.mem_filter, Collatz.mem_anchors, Finset.mem_Icc, and_assoc]
      rfl
    simp only [ha]
    exact hw D hd hs

#print axioms positive_density_collatz_and_collatzAccel_reaches_of_not_three_dvd
#print axioms Collatz.failure_positive_density
#print axioms Collatz.Pair.tailBound
#print axioms Collatz.uniformPrefixTransfer
#print axioms Collatz.balancedMerger_tail
#print axioms Collatz.balancedMerger_tail_lower
#print axioms Collatz.balancedMerger_exp
#print axioms Collatz.critical_merger_abundance
#print axioms Collatz.counterexample_forces_critical_misses
#print axioms Collatz.conjecture_of_critical_windows
#print axioms Collatz.critical_coverage_iff
#print axioms Collatz.Trace.trace_criterion_iff
#print axioms Collatz.Trace.peakCandidate_card
#print axioms Collatz.Trace.optimal_candidate_criterion_iff
#print axioms Collatz.Trace.cycle_threshold_iff
#print axioms Collatz.Trace.optimal_stability_iff
#print axioms Collatz.Trace.conjecture_of_periodic_bounds
#print axioms Collatz.Trace.conjecture_of_capped_bounds
#print axioms Collatz.Trace.excursionPeak_not_pass
#print axioms Collatz.Trace.excursionStart_reaches

#print axioms Collatz.Descent.missed_card
#print axioms Collatz.Descent.rejected_card
#print axioms Collatz.Descent.count_fails_le
#print axioms Collatz.Descent.ordinaryMiss_card
#print axioms Collatz.Descent.ordinaryMiss_zero_density

#print axioms Collatz.Digit.total_power
#print axioms Collatz.Digit.sample_eq_projection
#print axioms Collatz.Digit.sample_transfer
#print axioms Collatz.Passage.uniform_power
#print axioms Collatz.Passage.uniform_landing
#print axioms Collatz.Passage.uniform_avoidance
#print axioms Collatz.Passage.ordinary_power
#print axioms Collatz.Passage.ordinary_nine_two_hundredths
#print axioms Collatz.Passage.all_endpoints
#print axioms Collatz.Passage.growing
#print axioms Collatz.Passage.forward

#print axioms Collatz.Mean.harmonic
#print axioms Collatz.Mean.tail_bound
#print axioms Collatz.Mean.Label.hasMean
#print axioms Collatz.Mean.uniform_density
#print axioms Collatz.Mean.target_density
#print axioms Collatz.Mean.misses_gap
#print axioms Collatz.Mean.subcritical_law
#print axioms Collatz.Mean.subcritical_coverage

#print axioms Collatz.Mean.landing_uniform
#print axioms Collatz.Mean.limiting_landing
#print axioms Collatz.Mean.landsIn_density
#print axioms Collatz.Mean.limiting_approx

run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut n : Nat := 0
  let mut modules : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`Challenge).isPrefixOf mod then
      throwError "Unexpected challenge import {mod}"
    if (`Collatz).isPrefixOf mod || (`CollatzPosDens).isPrefixOf mod then
      modules := modules + 1
      for decl in data.constNames do
        n := n + 1
        for ax in ← collectAxioms decl do
          unless allowed.contains ax do
            throwError "{decl} depends on unexpected axiom {ax}"
  if n == 0 then
    throwError "No project declarations checked"
  logInfo m!"Audited {n} declarations in {modules} modules."
