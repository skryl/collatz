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

open scoped Classical in
example :
    ∃ K : ℝ, 0 < K ∧ ∀ B > 0, ∀ X : ℕ,
      (((Finset.Icc 1 X).filter (fun n =>
        ∀ t, 19*t ≤ 3968 * (X.log2 + 1) → B <
          (fun m : ℕ => if m % 2 = 0 then m / 2 else 3 * m + 1)^[t] n)).card : ℝ) *
        (B:ℝ)^(9/200:ℝ) ≤ K * X :=
  Collatz.Deadline.barrier_explicit

example :
    (∀ d N : ℕ, ∃ X ≥ N,
      d * Collatz.Deadline.scan (209 * (X.log2 + 1)) (2^Nat.sqrt X.log2) X < X) ↔
    (∀ n : ℕ, 0 < n → ∃ k : ℕ,
      (fun m : ℕ => if m % 2 = 0 then m / 2 else 3 * m + 1)^[k] n = 1) :=
  Collatz.Deadline.integer_209_iff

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
        K * X * c^R * ((9659067/10000000:ℝ)^R + A.card / (2:ℝ)^R) :=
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

open Filter Topology in
open scoped Classical in
example :
    let C := fun m : ℕ => if m % 2 = 0 then m / 2 else 3*m+1
    let H := fun (b : ℕ) (x : ℝ) =>
      Tendsto (fun X : ℕ =>
        (((Finset.Icc 1 X).filter (fun n => ∃ k : ℕ, C^[k] n = b)).card : ℝ)/X)
        atTop (𝓝 x)
    ∃ (h : ℝ) (a : ℕ → ℝ), H 1 h ∧
      (∀ j, H ((4^(j+2)-1)/3) (a j)) ∧
      (∀ j, 0 < a j ↔ ¬ 3 ∣ (j+2)) ∧ HasSum a h ∧
      ((∀ ε : ℝ, 0 < ε → ∃ J : ℕ, 1-ε < ∑ j ∈ Finset.range J, a j) ↔
        ∀ n : ℕ, 0 < n → ∃ k : ℕ, C^[k] n = 1) := by
  intro C H
  have he (b : ℕ) (x : ℝ) : H b x ↔ Collatz.Mean.HasDensity (Collatz.ReachesTarget b) x := by
    rfl
  obtain ⟨h,a,hh,hd,hp,hs,hc⟩ := Collatz.Branch.terminal_mass
  refine ⟨h,a,(he _ _).mpr hh,?_,hp,hs,hc⟩
  intro j
  rw [he, ← Collatz.Branch.root_eq,show (3 * Collatz.Branch.root j + 1 - 1)/3 =
    Collatz.Branch.root j by omega]
  exact hd j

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

#print axioms Collatz.Branch.root_eq
#print axioms Collatz.Branch.partition
#print axioms Collatz.Branch.unique
#print axioms Collatz.Branch.member_target
#print axioms Collatz.Branch.triple_zero
#print axioms Collatz.Branch.mass_tail
#print axioms Collatz.Branch.branch_sum
#print axioms Collatz.Branch.terminal_mass
#print axioms Collatz.Branch.countable
#print axioms Collatz.Branch.component_law
#print axioms Collatz.Branch.component_tail
#print axioms Collatz.Branch.changed_cycle
#print axioms Collatz.Branch.perturbation

#print axioms Collatz.Pattern.alternating
#print axioms Collatz.Pattern.compatible
#print axioms Collatz.Pattern.paired8
#print axioms Collatz.Pattern.six

#print axioms Collatz.Deadline.exact_time
#print axioms Collatz.Deadline.barrier_time
#print axioms Collatz.Deadline.barrier_explicit

#print axioms Collatz.Deadline.late_zero
#print axioms Collatz.Deadline.visits
#print axioms Collatz.Deadline.short_209
#print axioms Collatz.Deadline.critical_209_iff
#print axioms Collatz.Deadline.scan_eq
#print axioms Collatz.Deadline.integer_209_iff

example :
    (∀ d N : ℕ, ∃ X ≥ N,
      d * Collatz.Deadline.scan (723 * (X.log2 + 1) / 100)
        (2^Nat.sqrt X.log2) X < X) ↔
    (∀ n : ℕ, 0 < n → ∃ k : ℕ,
      (fun m : ℕ => if m % 2 = 0 then m / 2 else 3 * m + 1)^[k] n = 1) :=
  Collatz.Clock.integer_723_iff

open scoped Classical in
example :
    (∀ d : ℕ, ∃ N, ∀ L ≥ N,
      let X := 2^L
      let D := 2^Nat.sqrt L
      let T := fun m : ℕ => if m % 2 = 0 then m / 2 else (3*m+1)/2
      d * Collatz.gapSum D 0 (X + D)
        (Collatz.anchors (fun n => ∃ j, T^[j] n = 1 ∧ Collatz.oddInputs j n ≤ 3*L)
          (X + D - 1)).sort < X) ↔
    (∀ n : ℕ, 0 < n → ∃ k : ℕ,
      (fun m : ℕ => if m % 2 = 0 then m / 2 else 3 * m + 1)^[k] n = 1) :=
  Collatz.Clock.all_dyadic_gaps_iff

open Filter Topology ProbabilityTheory in
open scoped Classical in
example :
    let C := fun n : ℕ => if n % 2 = 0 then n/2 else 3*n+1
    let α := Real.log 3 / Real.log 2
    let d := 1 - α/2
    let x := fun X : ℕ => ((X.log2 + 1 : ℕ) : ℝ)
    ∃ h : ℝ, 0 < h ∧ h ≤ 1 ∧
      (h = 1 ↔ ∀ n : ℕ, 0 < n → ∃ i : ℕ, C^[i] n = 1) ∧
      ∀ (k : ℕ → ℕ) (t : ℝ),
        Tendsto (fun X => ((k X : ℝ) - 3/(2*d) * x X)/Real.sqrt (x X)) atTop (𝓝 t) →
        Tendsto (fun X => (((Finset.Icc 1 X).filter (fun n =>
          ∃ j ≤ k X, C^[j] n = 1)).card : ℝ)/X)
          atTop (𝓝 (h * (gaussianReal 0 ((1+α)^2/(4*d^3)).toNNReal).real (Set.Iic t))) := by
  intro C α d x
  obtain ⟨h,hp,hu,he,_,hl,_⟩ := Collatz.Clock.clocks
  obtain ⟨hr,hv,_⟩ := Collatz.Clock.clock_constants
  refine ⟨h,hp,hu,he,?_⟩
  intro k t hk
  have hc : Collatz.Clock.cutoff 1 1 k = fun X =>
      ((k X : ℝ) - 3/(2*d) * x X)/Real.sqrt (x X) := by
    unfold Collatz.Clock.cutoff
    rw [hr]
    rfl
  rw [← hc] at hk
  have hlim := hl.transition k hk
  unfold Collatz.Clock.gaussian at hlim
  rw [hv] at hlim
  have hq (X : ℕ) : ((Finset.Icc 1 X).filter (fun n => ∃ j ≤ k X, C^[j] n = 1)) =
      Collatz.anchors (Collatz.Deadline.By (k X) 1) X := by
    ext n
    rw [Finset.mem_filter, Collatz.mem_anchors, Finset.mem_Icc, and_assoc]
    rfl
  simp only [hq]
  exact hlim

#print axioms Collatz.Clock.clock_constants
#print axioms Collatz.Clock.indexed_transfer
#print axioms Collatz.Clock.clock_step
#print axioms Collatz.Clock.oddInputs_cos_error
#print axioms Collatz.Clock.model_step
#print axioms Collatz.Clock.iteration
#print axioms Collatz.Clock.Additive.cos_limit
#print axioms Collatz.Clock.tendsto_cdf_of_cos_moving
#print axioms Collatz.Clock.Additive.law
#print axioms Collatz.Clock.clocks
#print axioms Collatz.Clock.ordinary_targets
#print axioms Collatz.Clock.shortcut_targets
#print axioms Collatz.Clock.captures723
#print axioms Collatz.Clock.integer_723_iff
#print axioms Collatz.Clock.critical_723_iff
#print axioms Collatz.Clock.short_723
#print axioms Collatz.Clock.dyadic_241_iff
#print axioms Collatz.Clock.dyadic_three_iff
#print axioms Collatz.Clock.dyadic_gaps_iff
#print axioms Collatz.Clock.all_dyadic_gaps_iff

#print axioms Collatz.Clock.discord
#print axioms Collatz.Clock.Tracks.short_transition
#print axioms Collatz.Clock.three_centers
#print axioms Collatz.Clock.restricted_step
#print axioms Collatz.Clock.selected_avg
#print axioms Collatz.Clock.Additive.tail
#print axioms Collatz.Clock.Tracks.critical_bound
#print axioms Collatz.Clock.Tracks.sequence_iff
#print axioms Collatz.Clock.ordinary_transition
#print axioms Collatz.Clock.shortcut_transition
#print axioms Collatz.Clock.odd_transition
#print axioms Collatz.Clock.sparse_scan_iff
#print axioms Collatz.Clock.budget_sparse_iff
#print axioms Collatz.Clock.gap_transition

open Filter Topology in
example (j : ℕ → ℕ) :
    Tendsto (fun L => (Collatz.Clock.dyadicGaps (j L) L : ℝ)/(2:ℝ)^L) atTop (𝓝 0) ↔
    (∀ n : ℕ, 0 < n → ∃ k : ℕ,
      (fun m : ℕ => if m % 2 = 0 then m / 2 else 3 * m + 1)^[k] n = 1) ∧
    Tendsto (fun L => ((j L:ℝ) - (L+1:ℝ)/(2-Real.log 3/Real.log 2)) /
      Real.sqrt (L+1:ℝ)) atTop atTop :=
  Collatz.Clock.gap_transition j

open Filter Topology in
open scoped Classical in
example {A : ℝ} (ha : 0 < A) (k D : ℕ → ℕ)
    (hd : ∀ᶠ X : ℕ in atTop, 1 ≤ D X ∧ D X ≤ ⌊Real.exp (A*Real.sqrt (Real.log X))⌋₊) :
    let C := fun n : ℕ => if n % 2 = 0 then n/2 else 3*n+1
    let x := fun X : ℕ => ((X.log2 + 1 : ℕ):ℝ)
    Tendsto (fun X => (((Finset.Icc 1 X).filter (fun n =>
      ∀ i < D X, ¬ ∃ j ≤ k X, C^[j] (n+i) = 1)).card : ℝ)/X) atTop (𝓝 0) ↔
    (∀ n : ℕ, 0 < n → ∃ j : ℕ, C^[j] n = 1) ∧
    Tendsto (fun X => ((k X:ℝ) - 3/(2-Real.log 3/Real.log 2)*x X) /
      Real.sqrt (x X)) atTop atTop := by
  intro C x
  have he := Collatz.Clock.ordinary_transition ha k D hd
  have hr : Collatz.Clock.rate 1 1 = 3/(2-Real.log 3/Real.log 2) := by
    rw [Collatz.Clock.clock_constants.1, Collatz.Clock.drift, Collatz.Clock.alpha,
      show 2*(1-Real.log 3/Real.log 2/2) = 2-Real.log 3/Real.log 2 by ring]
  have hw (X : ℕ) : ((Finset.Icc 1 X).filter (fun n =>
      ∀ i < D X, ¬ ∃ j ≤ k X, C^[j] (n+i) = 1)) =
      Collatz.anchors (Collatz.Deadline.Miss (k X) (D X)) X := by
    ext n
    rw [Finset.mem_filter, Collatz.mem_anchors, Finset.mem_Icc, and_assoc]
    rfl
  unfold Collatz.Clock.cutoff at he
  simp only [Collatz.Deadline.scan_eq, hr] at he
  simp only [hw]
  exact he

#print axioms Collatz.Clock.early_pair

open scoped Classical in
example :
    ∃ K : ℝ, 0 < K ∧ ∀ B > 0, ∀ X : ℕ,
      (((Finset.Icc 1 X).filter (fun n =>
        ∀ t, 19*t ≤ 3968 * (X.log2 + 1) → B <
          (fun m : ℕ => if m % 2 = 0 then m / 2 else 3 * m + 1)^[t] n)).card : ℝ) *
        (B:ℝ)^(12511/250000:ℝ) ≤ K * X :=
  Collatz.Deadline.barrier_adaptive

#print axioms Collatz.Adaptive.advance
#print axioms Collatz.Adaptive.blocked_card
#print axioms Collatz.Adaptive.rejected_card
#print axioms Collatz.Adaptive.gain
#print axioms Collatz.Passage.ordinary_adaptive
#print axioms Collatz.Deadline.barrier_adaptive

example (L : ℕ → ℕ) :
    let C := fun m : ℕ => if m % 2 = 0 then m / 2 else 3 * m + 1
    let T := fun m : ℕ => if m % 2 = 0 then m / 2 else (3 * m + 1) / 2
    let unit := fun M : ℕ => 0 < M ∧ M % 2 = 1 ∧ M % 3 ≠ 0
    let arrive := fun M j x : ℕ =>
      0 < x ∧ T^[j] x = M ∧ ∀ i ≤ j, T^[i] x ≤ 2*M
    let retained := fun M : ℕ =>
      (∃ x, arrive M (L M.log2) x) ∨
      (∃ u j : ℕ, u^2 ≤ M ∧ 3*M.log2/2 ≤ j ∧ j < L M.log2 ∧ arrive M j u)
    let depth := fun M : ℕ =>
      let t := L M.log2
      min M (t + ((Finset.Icc 1 M).image (T^[t])).card)
    let q := fun M j : ℕ => Collatz.Trace.optimalRatio M j M
    ((∀ M : ℕ, 7 ≤ M → unit M → retained M → q M (2 * depth M) = q M (depth M)) ∧
      (∀ d : ℕ, 0 < d → ∃ R : ℕ, d ≤ R ∧
        ∀ M : ℕ, R ≤ M → 2*M ≤ 3*R → 7 ≤ M → unit M → retained M →
          q M (depth M) < 1/d)) ↔
    (∀ n : ℕ, 0 < n → ∃ k : ℕ, C^[k] n = 1) :=
  Collatz.Trace.compressed_criterion_iff L

example (L : ℕ → ℕ) (k : ℕ) :
    (Collatz.Trace.retainedValues L k).card ≤
      ((Finset.Icc 1 (2^(k+2))).image
        ((fun m : ℕ => if m % 2 = 0 then m / 2 else (3*m+1)/2)^[L k])).card +
          L k * Nat.sqrt (2^(k+1)) :=
  Collatz.Trace.retainedValues_card L k

open scoped Classical in
private theorem expanded_misses (D X : ℕ) :
    ((Finset.Icc 1 X).filter (fun n => ∀ i < D, ¬ ∃ k : ℕ,
      (fun m : ℕ => if m % 2 = 0 then m / 2 else 3*m + 1)^[k] (n+i) = 1)).card =
      Collatz.count (Collatz.Misses D) X := by
  apply congrArg Finset.card
  ext n
  rw [Finset.mem_filter, Collatz.mem_anchors, Finset.mem_Icc, and_assoc]
  rfl

open scoped Classical in
example :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      (¬ (∀ n : ℕ, 0 < n → ∃ k : ℕ,
        (fun m : ℕ => if m % 2 = 0 then m / 2 else 3*m + 1)^[k] n = 1) →
       ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ, ∀ X ≥ N, ∀ D : ℕ, 1 ≤ D → (D:ℝ) ≤ (X:ℝ)^c →
        ρ * Real.exp (-C * (Real.log D)^2 / Real.log X) ≤
          (((Finset.Icc 1 X).filter (fun n => ∀ i < D, ¬ ∃ k : ℕ,
            (fun m : ℕ => if m % 2 = 0 then m / 2 else 3*m + 1)^[k] (n+i) = 1)).card : ℝ) / X) :=
  by
    simp only [expanded_misses]
    exact Collatz.quadratic_coverage

open scoped Classical in
example :
    let C := fun m : ℕ => if m % 2 = 0 then m / 2 else 3*m + 1
    ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ p : ℝ, 0 < p → p ≤ p₀ →
      ((∀ N : ℕ, ∃ X ≥ N,
        (((Finset.Icc 1 X).filter (fun n => ∀ i < ⌊(X:ℝ)^p⌋₊, ¬ ∃ k : ℕ,
          C^[k] (n+i) = 1)).card : ℝ) / X ≤ (X:ℝ)^(-(p/100))) ↔
       (∀ n : ℕ, 0 < n → ∃ k : ℕ, C^[k] n = 1)) :=
  by
    simp only [expanded_misses]
    exact Collatz.polynomial_coverage_iff

example :
    (∀ a : ℕ, 1 ≤ a → ∃ m j : ℕ, a ≤ m ∧
      2^(a*m) * Collatz.budgetMissCount j (2^(m^2)) (2^(m^3)) < 2^(m^3)) ↔
    (∀ n : ℕ, 0 < n → ∃ k : ℕ,
      (fun m : ℕ => if m % 2 = 0 then m / 2 else 3*m + 1)^[k] n = 1) :=
  Collatz.cubic_budget_iff

example :
    (∀ a : ℕ, 1 ≤ a → ∃ m j : ℕ, a ≤ m ∧
      2^(a*m) * Collatz.gapSum (2^(m^2)) 0 (2^(m^3)+2^(m^2))
        (Collatz.anchors (fun n => ∃ t : ℕ,
          (fun z : ℕ => if z % 2 = 0 then z / 2 else (3*z+1)/2)^[t] n = 1 ∧
          Collatz.oddInputs t n ≤ j) (2^(m^3)+2^(m^2)-1)).sort < 2^(m^3)) ↔
    (∀ n : ℕ, 0 < n → ∃ k : ℕ,
      (fun m : ℕ => if m % 2 = 0 then m / 2 else 3*m + 1)^[k] n = 1) :=
  Collatz.cubic_gaps_iff

#print axioms Collatz.Trace.compressed_criterion_iff
#print axioms Collatz.dyadic_merger
#print axioms Collatz.quadratic_coverage
#print axioms Collatz.polynomial_criterion
#print axioms Collatz.polynomial_coverage_iff
#print axioms Collatz.moving_budget_iff
#print axioms Collatz.cubic_budget_iff
#print axioms Collatz.cubic_gaps_iff

example (s k t b : ℕ) (ht : b*k ≤ t) (hn : k+8 ≤ 8*2^b) :
    let H := Real.binEntropy (Real.log 2 / Real.log 3) / Real.log 2
    let T := fun n : ℕ => if n%2=0 then n/2 else (3*n+1)/2
    (((Finset.Ico s (s+2^k)).image (fun n => (T^[t] n, Collatz.oddInputs t n))).card : ℝ) ≤
      64 * (2:ℝ)^(H*k) :=
  Collatz.Trace.jointImage_entropy s k t b ht hn

example (A : Finset ℕ) (s k : ℕ) (ha : A ⊆ Finset.Ico s (s+2^k))
    (hp : ∀ x ∈ A, ∃ j : ℕ, 0 < j ∧
      (fun n : ℕ => if n%2=0 then n/2 else (3*n+1)/2)^[j] x = x) :
    (A.card : ℝ) ≤ 64 * (2:ℝ)^((Real.binEntropy (Real.log 2 / Real.log 3) / Real.log 2)*k) :=
  Collatz.Trace.periodic_translated A s k ha hp

example (k : ℕ) :
    let t := ((k+2).log2+1)*(k+2)
    let T := fun n : ℕ => if n%2=0 then n/2 else (3*n+1)/2
    ((((Finset.Icc 1 (2^(k+2))).image (T^[t])).card + t * Nat.sqrt (2^(k+1)) : ℕ):ℝ)
      ≤ 192 * (2:ℝ)^((Real.binEntropy (Real.log 2 / Real.log 3) / Real.log 2)*k) :=
  Collatz.Trace.octaveBudget_limit k

#print axioms Collatz.Trace.octaveBudget_eighteen
#print axioms Collatz.Trace.octaveBudget_limit
#print axioms Collatz.Trace.explored_card_limit
#print axioms Collatz.Trace.simple_visits_limit
#print axioms Collatz.Trace.periodic_translated
#print axioms Collatz.Trace.jointImage_entropy
#print axioms Collatz.Trace.jointImage_linear

open Filter Topology in
example :
    ∃ x : ℝ, 8/5 < x ∧ x < 2 ∧
      x * Real.log x - (x-1)*Real.log (x-1) = Real.log 3 ∧
      Real.log 3 < x * Real.log 2 ∧
      ∃ m : ℕ → ℕ, (∀ n s, m n ≤ s ↔
        ∀ v < 2*3^(n+1), v%2=1 → v%3≠0 →
          ∃ y e : ℕ → ℕ, y 0 = v ∧ (∀ i ≤ n, y i % 3 ≠ 0) ∧
            (∀ i < n, 0 < e i ∧ 2^(e i)*y i = 3*y (i+1)+1) ∧
            ∑ i ∈ Finset.range n, e i ≤ s) ∧
      (∀ n : ℕ, 0 < n → x < (m n : ℝ)/n) ∧
      Tendsto (fun n : ℕ => (m n : ℝ)/n) atTop (𝓝 x) :=
  Collatz.Carry.uniform_threshold

example {a b : ℕ} (hb : 0 < b) (hba : b < a) :
    (∃ n : ℕ, 0 < n ∧
      ∀ x < 2*3^(n+1), x%2=1 → x%3≠0 →
        ∃ y e : ℕ → ℕ, y 0 = x ∧ (∀ i ≤ n, y i % 3 ≠ 0) ∧
          (∀ i < n, 0 < e i ∧ 2^(e i)*y i = 3*y (i+1)+1) ∧
          ∑ i ∈ Finset.range n, e i ≤ a*n/b) ↔
      3^b*b^b*(a-b)^(a-b) < a^a :=
  Collatz.Carry.finite_cut hb hba

#print axioms Collatz.Carry.first_small
#print axioms Collatz.Carry.cheap_in_mean
#print axioms Collatz.Carry.worst_tests
#print axioms Collatz.Carry.root_unique
#print axioms Collatz.Carry.worst_endpoint
#print axioms Collatz.Carry.finite_cut
#print axioms Collatz.Carry.finite_worst
#print axioms Collatz.Carry.uniform_threshold

example {x : ℝ} (hx : 1 < x)
    (he : x*Real.log x - (x-1)*Real.log (x-1) = Real.log 3) :
    16417941206/10000000000 < x ∧ x < 16417941209/10000000000 := by
  have h := Collatz.Carry.root_bounds hx he
  constructor <;> linarith only [h.1,h.2]

#print axioms Collatz.Carry.root_bounds

example (k n : ℕ) (hn : 0 < n) (hu : n < 2^k)
    (hq : Collatz.oddInputs (9*k) n ≤ 5*k) :
    ∃ i ≤ 9*k+70, (fun m : ℕ => if m%2=0 then m/2 else (3*m+1)/2)^[i] n = 1 :=
  Collatz.Bias.short_certificate k n hn hu hq

open Filter Topology in
example {w : ℕ → ℝ}
    (hw : Tendsto (fun X => w X / Real.sqrt (↑(X.log2 + 1):ℝ)) atTop atTop) :
    let c := 1 / (1 - (Real.log 3 / Real.log 2) / 2)
    Tendsto (fun X : ℕ => (Collatz.count (fun n => ∃ (t : ℕ) (q : ℝ),
      4*w X ≤ q ∧ 4*q + 18*w X ≤ (t:ℝ) - c * (↑(X.log2+1):ℝ) ∧
      ¬ (q < 2*(Collatz.oddInputs t n:ℝ)-t ↔
        ¬ ∃ i : ℕ, (fun m : ℕ => if m%2 = 0 then m/2 else 3*m+1)^[i] n = 1)) X : ℝ) / X)
      atTop (𝓝 0) := by
  have h := Collatz.Bias.uniform_separation hw
  unfold Collatz.Bias.Rare Collatz.Clock.rate at h
  rw [zero_div,add_zero] at h
  exact h

open Filter Topology in
example {h : ℝ} (hd : Collatz.Mean.HasDensity Collatz.Reaches h) :
    Tendsto (fun X : ℕ => (Collatz.count
      (fun n => 5*(X.log2+1) < Collatz.oddInputs (9*(X.log2+1)) n) X : ℝ)/X)
      atTop (𝓝 (1-h)) :=
  Collatz.Bias.nine_limit hd

open scoped Classical in
example :
    (∀ d K : ℕ, ∃ k ≥ K,
      d * ((Finset.range (2^(9*k))).filter fun w =>
        5*k < Collatz.Digit.ones (9*k) w ∧
          ∃ y, 1 ≤ y ∧ y ≤ 2^k-1 ∧
            2^(9*k) ∣ 3^(Collatz.Digit.ones (9*k) w) * y +
              Collatz.Digit.num (9*k) w).card < 2^k-1) ↔
    (∀ n : ℕ, 0 < n → ∃ k : ℕ,
      (fun m : ℕ => if m%2 = 0 then m/2 else 3*m+1)^[k] n = 1) :=
by
  have he (k : ℕ) : Collatz.Bias.heavy k =
      ((Finset.range (2^(9*k))).filter fun w =>
        5*k < Collatz.Digit.ones (9*k) w ∧
          ∃ y, 1 ≤ y ∧ y ≤ 2^k-1 ∧
            2^(9*k) ∣ 3^(Collatz.Digit.ones (9*k) w) * y +
              Collatz.Digit.num (9*k) w).card := by
    unfold Collatz.Bias.heavy Collatz.Bias.wordCount Collatz.Bias.Selected
    congr 2
  simp only [← he]
  exact Collatz.Bias.heavy_iff

#print axioms Collatz.Bias.Rare.of_targets
#print axioms Collatz.Bias.uniform_separation
#print axioms Collatz.Bias.late
#print axioms Collatz.Bias.visit_of_accept
#print axioms Collatz.Bias.short_certificate
#print axioms Collatz.Bias.certificate_limit
#print axioms Collatz.Bias.nine_limit
#print axioms Collatz.Bias.nine_iff
#print axioms Collatz.Bias.wordCount_eq
#print axioms Collatz.Bias.heavy_limit
#print axioms Collatz.Bias.heavy_iff

open Filter Topology in
example {a b : ℕ} (hb : 0 < b) (hba : b < a) (g : ℕ → ℕ) (hg : ∀ n, 0 < g n)
    (hmod : Tendsto (fun n : ℕ => (3:ℝ)^(g n)/n) atTop (𝓝 0)) :
    (∀ᶠ n : ℕ in atTop, ∀ x r : ℕ, x%3 ≠ 0 → r%3 ≠ 0 → ∀ t ≥ a*n/b,
      ∃ w : List ℕ, Collatz.Carry.Positive w ∧ w.length = n ∧ w.sum = t ∧
        ∃ y : ℕ, y%3 ≠ 0 ∧ y ≡ r [MOD 3^(g n)] ∧
          2^t*x = 3^n*y + Collatz.Carry.code w) ↔
    3^b*b^b*(a-b)^(a-b) < a^a :=
  Collatz.Carry.rational_exact hb hba g hg hmod

open Filter Topology in
example (d g : ℕ → ℕ) (hg : ∀ X, 0 < g X)
    (hd : Tendsto (fun X : ℕ => (d X:ℝ)/Real.log X) atTop (𝓝 0))
    (hr : Tendsto (fun X : ℕ => (3:ℝ)^g X/Real.log X) atTop (𝓝 0)) :
    let T := fun n : ℕ => if n%2=0 then n/2 else (3*n+1)/2
    let C := fun n : ℕ => if n%2=0 then n/2 else 3*n+1
    ∀ᶠ X : ℕ in atTop, ∃ u v : ℕ,
      41.677647 * Real.log X < u ∧ 67.063075 * Real.log X < v ∧
      ∀ a : ℕ, a%3 ≠ 0 → ∃ y : Fin (2^(d X)) → ℕ, Function.Injective y ∧ ∀ j,
        X < 2*y j ∧ y j ≤ X ∧ y j%2 = 1 ∧ y j ≡ a [MOD 3^(g X)] ∧
        T^[u] (y j) = 1 ∧ (∀ i < u, T^[i] (y j) ≠ 1) ∧
        C^[v] (y j) = 1 ∧ (∀ i < v, C^[i] (y j) ≠ 1) :=
  Collatz.Carry.long_octaves d g hg hd hr

open Filter in
example :
    let T := fun n : ℕ => if n%2=0 then n/2 else (3*n+1)/2
    let C := fun n : ℕ => if n%2=0 then n/2 else 3*n+1
    ∀ᶠ X : ℕ in atTop, ∃ y u v : ℕ, X < 2*y ∧ y ≤ X ∧ y%2 = 1 ∧
      41.677647 * Real.log X < u ∧ 67.063075 * Real.log X < v ∧
      T^[u] y = 1 ∧ (∀ i < u, T^[i] y ≠ 1) ∧ C^[v] y = 1 ∧ (∀ i < v, C^[i] y ≠ 1) :=
  Collatz.Carry.long_starts

#print axioms Collatz.Carry.lowCost_fraction
#print axioms Collatz.Carry.atypical_exp
#print axioms Collatz.Carry.UnitMarginals.ae_lower
#print axioms Collatz.Carry.ae_minCost_of_uniform
#print axioms Collatz.Carry.arrive_all
#print axioms Collatz.Carry.rational_exact
#print axioms Collatz.Carry.prescribed
#print axioms Collatz.Carry.Path.positive_limit
#print axioms Collatz.Carry.long_path
#print axioms Collatz.Carry.slow_ceiling
#print axioms Collatz.Carry.common_clocks
#print axioms Collatz.Carry.many_slow_octaves
#print axioms Collatz.Carry.ratio_bounds
#print axioms Collatz.Carry.long_octaves
#print axioms Collatz.Carry.long_starts

open Filter Topology in
example {h : ℝ} (hd : Collatz.Mean.HasDensity Collatz.Reaches h)
    (m : ℕ → ℕ)
    (hm : Tendsto (fun N : ℕ => (m N:ℝ) / Real.sqrt (↑(N.log2+1):ℝ)) atTop atTop)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ t ≥ m N, Collatz.Bias.average Collatz.Bias.pairs N t ∈
      Set.Icc ((1-h)/4-ε) (1-h+ε) :=
  Collatz.Bias.pairs_observable.interval hd hm ε he

example :
    let T := fun n : ℕ => if n%2=0 then n/2 else (3*n+1)/2
    let k := fun N : ℕ => N.log2+1
    let s := fun N => Nat.findGreatest (fun j => 4^j ≤ 4^(k N)*3^j) (5*k N)
    let l := fun N => ((k N).sqrt+1) * ((k N).log2+1)
    (∀ d K : ℕ, ∃ N ≥ K, d * (∑ n ∈ Finset.Icc 1 N,
      ((Finset.range (l N)).filter fun i => T^[s N + i] n % 4 = 3).card) < l N * N) ↔
    (∀ n : ℕ, 0 < n → ∃ k : ℕ,
      (fun m : ℕ => if m%2 = 0 then m/2 else 3*m+1)^[k] n = 1) := by
  have ht := Collatz.Bias.scan_iff
  simp only [Collatz.Bias.scan_exact] at ht
  exact ht

#print axioms Collatz.Bias.block_law
#print axioms Collatz.Bias.block_observable
#print axioms Collatz.Bias.pairs_observable
#print axioms Collatz.Bias.Observable.separate
#print axioms Collatz.Bias.Observable.interval
#print axioms Collatz.Bias.Observable.sparse_iff
#print axioms Collatz.Bias.Observable.zero_iff
#print axioms Collatz.Bias.scanStart_eq
#print axioms Collatz.Bias.scan_iff

open Filter Topology in
example {h : ℝ} (hd : Collatz.Mean.HasDensity Collatz.Reaches h) (ε : ℝ) (he : 0 < ε) :
    let T := fun n : ℕ => if n%2=0 then n/2 else (3*n+1)/2
    let c := Real.log 2 - Real.log 3 / 2
    ∀ᶠ m : ℕ in atTop,
      (∑ n ∈ Finset.Icc 1 (2^m), (2*(↑(T^[m] n%2):ℝ)-1)/n) / m ∈
        Set.Icc (c*(1-h)/4 - ε) (c*(1-h) + ε) :=
  Collatz.Harmonic.bounds hd ε he

open Filter Topology in
example :
    let T := fun n : ℕ => if n%2=0 then n/2 else (3*n+1)/2
    Tendsto (fun m : ℕ =>
        (∑ n ∈ Finset.Icc 1 (2^m), (2*(↑(T^[m] n%2):ℝ)-1)/n)/m)
      atTop (𝓝 0) ↔
    (∀ n : ℕ, 0 < n → ∃ k : ℕ,
      (fun m : ℕ => if m%2 = 0 then m/2 else 3*m+1)^[k] n = 1) :=
  Collatz.Harmonic.zero_iff

example :
    let T := fun n : ℕ => if n%2=0 then n/2 else (3*n+1)/2
    (∀ d K : ℕ, ∃ m ≥ K, 0 < m ∧
      (d:ℝ) * (∑ n ∈ Finset.Icc 1 (2^m), (2*(↑(T^[m] n%2):ℝ)-1)/n) < m) ↔
    (∀ n : ℕ, 0 < n → ∃ k : ℕ,
      (fun m : ℕ => if m%2 = 0 then m/2 else 3*m+1)^[k] n = 1) :=
  Collatz.Harmonic.comparison_iff

#print axioms Collatz.Harmonic.flow
#print axioms Collatz.Harmonic.prefix_bound
#print axioms Collatz.Harmonic.summation
#print axioms Collatz.Harmonic.high
#print axioms Collatz.Harmonic.flat_boundary
#print axioms Collatz.Harmonic.fixed_prefix
#print axioms Collatz.Harmonic.bounds
#print axioms Collatz.Harmonic.exact_law
#print axioms Collatz.Harmonic.component_formula
#print axioms Collatz.Harmonic.positive_of_fails
#print axioms Collatz.Harmonic.sparse_iff
#print axioms Collatz.Harmonic.zero_iff
#print axioms Collatz.Harmonic.comparison_iff

private theorem audit_count (P : ℕ → Prop) [DecidablePred P] (N : ℕ) :
    Collatz.count P N = ((Finset.Icc 1 N).filter P).card := by
  unfold Collatz.count
  congr 1
  ext n
  rw [Collatz.mem_anchors, Finset.mem_filter, Finset.mem_Icc, and_assoc]

open Filter Topology Collatz.Clock in
open scoped Classical in
example {h : ℝ} (hp : Collatz.Mean.HasDensity Collatz.Reaches h)
    {k L : ℕ → ℕ} {s r : ℝ}
    (hk : Tendsto (cutoff 1 0 k) atTop (𝓝 s))
    (hL : Tendsto (cutoff 1 1 L) atTop (𝓝 r)) (i j : ℕ → ℕ) :
    let T := fun n : ℕ => if n%2=0 then n/2 else (3*n+1)/2
    let C := fun n : ℕ => if n%2=0 then n/2 else 3*n+1
    Tendsto (fun N : ℕ => (((Finset.Icc 1 N).filter fun n =>
        T^[k N] n = T^[i N] 1 ∧ C^[L N] n = C^[j N] 1).card : ℝ) / N)
      atTop (𝓝 (h * min (gaussian 1 0 s) (gaussian 1 1 r) / 6)) :=
  by
    simp only [← audit_count]
    exact Collatz.Phase.joint_transition_one hp hk hL i j

open Filter Topology in
open scoped Classical in
example {t : ℕ → ℕ} (ht : Tendsto t atTop atTop) (k : ℕ → ℕ) :
    let T := fun n : ℕ => if n%2=0 then n/2 else (3*n+1)/2
    let C := fun n : ℕ => if n%2=0 then n/2 else 3*n+1
    Tendsto (fun N : ℕ => (((Finset.Icc 1 N).filter fun n =>
        T^[k N] n = t N).card : ℝ) / N) atTop (𝓝 0) ∧
    Tendsto (fun N : ℕ => (((Finset.Icc 1 N).filter fun n =>
        C^[k N] n = t N).card : ℝ) / N) atTop (𝓝 0) :=
  by
    simp only [← audit_count]
    exact ⟨Collatz.Phase.shortcut_diffuse ht k, Collatz.Phase.ordinary_diffuse ht k⟩

#print axioms Collatz.Phase.Family.balance
#print axioms Collatz.Phase.shortcut_joint
#print axioms Collatz.Phase.ordinary_joint
#print axioms Collatz.Phase.ordinary_uniform
#print axioms Collatz.Phase.moving_shortcut
#print axioms Collatz.Phase.moving_ordinary
#print axioms Collatz.Phase.shortcut_late_odd
#print axioms Collatz.Phase.ordinary_late_odd
#print axioms Collatz.Phase.shortcut_deadline
#print axioms Collatz.Phase.ordinary_deadline
#print axioms Collatz.Phase.shortcut_transient
#print axioms Collatz.Phase.ordinary_transient
#print axioms Collatz.Phase.shortcut_diffuse
#print axioms Collatz.Phase.ordinary_diffuse
#print axioms Collatz.Phase.reciprocal_prefix
#print axioms Collatz.Phase.first_scaled
#print axioms Collatz.Phase.visits_order
#print axioms Collatz.Phase.timed_joint_visits
#print axioms Collatz.Phase.timed_joint
#print axioms Collatz.Phase.joint_transition
#print axioms Collatz.Phase.joint_transition_one

open Filter Topology in
open scoped Classical in
example :
    let T := fun n : ℕ => if n%2=0 then n/2 else (3*n+1)/2
    let m := fun N : ℕ => 5 * (N.log2 + 1)
    (∀ d K : ℕ, ∃ N ≥ K, d * N^2 < (d+1) *
      (((Finset.Icc 1 N).product (Finset.Icc 1 N)).filter fun p =>
        T^[m N] p.1 = T^[m N] p.2 ∨ T^[m N] p.1 = T^[m N+1] p.2).card) ↔
    (∀ n : ℕ, 0 < n → ∃ k : ℕ,
      (fun m : ℕ => if m%2 = 0 then m/2 else 3*m+1)^[k] n = 1) :=
  Collatz.Phase.adjacent_scan_iff

open Filter Topology in
open scoped Classical in
example :
    let T := fun n : ℕ => if n%2=0 then n/2 else (3*n+1)/2
    let m := fun N : ℕ =>
      ⌊((1:ℝ)+0/2) / (1 - (Real.log 3 / Real.log 2)/2) * (↑(N.log2+1) : ℝ)⌋₊
    Tendsto (fun N : ℕ =>
      ((((Finset.Icc 1 N).product (Finset.Icc 1 N)).filter fun p =>
        T^[m N] p.1 = T^[m N] p.2).card : ℝ)/(N:ℝ)^2) atTop (𝓝 (1/8)) ↔
    (∀ n : ℕ, 0 < n → ∃ k : ℕ,
      (fun m : ℕ => if m%2 = 0 then m/2 else 3*m+1)^[k] n = 1) := by
  have ht := Collatz.Phase.center_energy_iff
  simp only [Collatz.Clock.rounded, zero_mul, add_zero] at ht
  exact ht

open Filter Topology in
open scoped Classical in
example :
    let T := fun n : ℕ => if n%2=0 then n/2 else (3*n+1)/2
    Tendsto (fun N : ℕ =>
      ((((Finset.Icc 1 N).product (Finset.Icc 1 N)).filter fun p =>
        ∃ k : ℕ, T^[k] p.1 = T^[k] p.2).card : ℝ)/(N:ℝ)^2) atTop (𝓝 (1/2)) ↔
    (∀ n : ℕ, 0 < n → ∃ k : ℕ,
      (fun m : ℕ => if m%2 = 0 then m/2 else 3*m+1)^[k] n = 1) :=
  Collatz.Phase.meeting_iff

#print axioms Collatz.Clock.Curve.uniform
#print axioms Collatz.Clock.Tracks.uniform
#print axioms Collatz.Clock.Tracks.all_widths
#print axioms Collatz.Phase.tail_bound
#print axioms Collatz.Phase.uniform_cap
#print axioms Collatz.Phase.collisions_iff
#print axioms Collatz.Phase.transition_energy_limit
#print axioms Collatz.Phase.center_energy_iff
#print axioms Collatz.Phase.late_energy_limit
#print axioms Collatz.Phase.coefficient_lower
#print axioms Collatz.Phase.coefficient_upper
#print axioms Collatz.Phase.cycles_iff
#print axioms Collatz.Phase.coefficient_iff
#print axioms Collatz.Phase.total_density
#print axioms Collatz.Phase.escape_density
#print axioms Collatz.Phase.no_escape_iff
#print axioms Collatz.Phase.tight_iff
#print axioms Collatz.Phase.Profile.slow_tail
#print axioms Collatz.Phase.meeting_limit
#print axioms Collatz.Phase.meeting_iff
#print axioms Collatz.Phase.late_remainder
#print axioms Collatz.Phase.uniform_energy
#print axioms Collatz.Phase.states_uniform
#print axioms Collatz.Phase.match_approx
#print axioms Collatz.Phase.two_times
#print axioms Collatz.Phase.match_transition
#print axioms Collatz.Phase.adjacent_limit
#print axioms Collatz.Phase.adjacent_scan_iff

open Filter Topology in
open scoped Classical in
example :
    let T := fun n : ℕ => if n%2=0 then n/2 else (3*n+1)/2
    let C := fun n : ℕ => if n%2=0 then n/2 else 3*n+1
    let e := fun (f : ℕ → ℕ) (k N : ℕ) =>
      ((((Finset.Icc 1 N).product (Finset.Icc 1 N)).filter fun p =>
        f^[k] p.1 = f^[k] p.2).card : ℝ)/(N:ℝ)^2
    Tendsto (fun N : ℕ => 2 * e T (5*(N.log2+1)) N - 3 * e C (8*(N.log2+1)) N)
      atTop (𝓝 0) ↔ ∀ n : ℕ, 2 < n → n ∉ Function.periodicPts T :=
  Collatz.Phase.contrast_limit_iff

open Filter Topology in
example :
    Tendsto Collatz.Phase.syncGap atTop (𝓝 0) ↔
    (∀ n : ℕ, 0 < n → ∃ k : ℕ,
      (fun m : ℕ => if m%2 = 0 then m/2 else 3*m+1)^[k] n = 1) :=
  Collatz.Phase.sync_gap_iff

open Filter Topology in
example :
    let T := fun n : ℕ => if n%2=0 then n/2 else (3*n+1)/2
    Tendsto Collatz.Phase.flightRate atTop (𝓝 0) ↔
      ∀ n : ℕ, 0 < n → ∃ j : ℕ, T^[j] n ∈ Function.periodicPts T :=
  Collatz.Phase.flight_iff

#print axioms Collatz.Phase.joined_early
#print axioms Collatz.Phase.async_meeting_limit
#print axioms Collatz.Phase.coefficient_components
#print axioms Collatz.Phase.submass_bound
#print axioms Collatz.Phase.sync_gap_limit
#print axioms Collatz.Phase.sync_gap_estimate
#print axioms Collatz.Phase.sync_gap_bounds
#print axioms Collatz.Phase.sync_gap_iff
#print axioms Collatz.Phase.flight_limit
#print axioms Collatz.Phase.flight_bounds
#print axioms Collatz.Phase.flight_iff
#print axioms Collatz.Phase.periods_bound
#print axioms Collatz.Phase.periods_upper
#print axioms Collatz.Phase.ordinary_states_uniform
#print axioms Collatz.Phase.ordinary_match_uniform
#print axioms Collatz.Phase.mixed_coefficient
#print axioms Collatz.Phase.mixed_match_uniform
#print axioms Collatz.Phase.shortcut_component
#print axioms Collatz.Phase.ordinary_component
#print axioms Collatz.Phase.coefficient_contrast
#print axioms Collatz.Phase.contrast_iff
#print axioms Collatz.Phase.contrast_limit_iff
#print axioms Collatz.Phase.contrast_center_iff

#print axioms Collatz.Phase.supported_card
#print axioms Collatz.Phase.submass_compressed
#print axioms Collatz.Phase.sync_gap_compressed
#print axioms Collatz.Phase.flight_compressed

#print axioms Collatz.Phase.reaches_small
#print axioms Collatz.Phase.cycle_fraction
#print axioms Collatz.Phase.second_cycle_bounds
#print axioms Collatz.Phase.sharp_contrast
#print axioms Collatz.Phase.density_interval
#print axioms Collatz.Phase.small_excess
#print axioms Collatz.Phase.cycle_reduce
#print axioms Collatz.Phase.extra_mass_iff
#print axioms Collatz.Phase.cycle_rate_limit
#print axioms Collatz.Phase.cycle_bounds
#print axioms Collatz.Phase.cycle_rate_iff
#print axioms Collatz.Phase.cycle_and_flight
#print axioms Collatz.Phase.ordinary_cycles_iff
#print axioms Collatz.Phase.sharp_gap_bounds

#print axioms Collatz.Intersection.finite_comparison
#print axioms Collatz.Intersection.entry_tracks
#print axioms Collatz.Intersection.small_atoms
#print axioms Collatz.Intersection.intersection_uniform
#print axioms Collatz.Intersection.sequence_iff
#print axioms Collatz.Intersection.center_limit
#print axioms Collatz.Intersection.center_iff
#print axioms Collatz.Intersection.component_bounds
#print axioms Collatz.Intersection.late
#print axioms Collatz.Intersection.scan_iff
#print axioms Collatz.Phase.paired_states_uniform
#print axioms Collatz.Phase.paired_match_uniform
#print axioms Collatz.Phase.pair_coefficient_formula
#print axioms Collatz.Phase.paired_iff
#print axioms Collatz.Phase.paired_gap_iff
#print axioms Collatz.Phase.paired_gap_bounds

#print axioms Collatz.Cut.translated_card_mod
#print axioms Collatz.Cut.shared_bound
#print axioms Collatz.Cut.joint_image_bound
#print axioms Collatz.Cut.excess_eq
#print axioms Collatz.Cut.excess_zero
#print axioms Collatz.Cut.grows_above
#print axioms Collatz.Cut.fixed_cut_iff
#print axioms Collatz.Cut.criterion

#print axioms Collatz.Cut.translated_sixth
#print axioms Collatz.Cut.joint_image_sixth
#print axioms Collatz.Cut.linear_bound
#print axioms Collatz.Cut.linear_bound_pairs
#print axioms Collatz.Cut.near_counts
#print axioms Collatz.Cut.peak_comparison
#print axioms Collatz.Cut.peak_of_resolution

#print axioms Collatz.Phase.same_uniform
#print axioms Collatz.Phase.diagonal_formula_sum
#print axioms Collatz.Phase.diagonal_deficit
#print axioms Collatz.Phase.trio_late
#print axioms Collatz.Phase.miss_split
#print axioms Collatz.Phase.miss_limit
#print axioms Collatz.Phase.miss_iff
#print axioms Collatz.Phase.visible_miss_limit
#print axioms Collatz.Phase.visible_miss_iff
#print axioms Collatz.Phase.no_repeat_iff
#print axioms Collatz.Phase.best_upper
#print axioms Collatz.Phase.best_lower
#print axioms Collatz.Phase.best_one_bounds
#print axioms Collatz.Phase.prediction_iff
#print axioms Collatz.Phase.correction_profile
#print axioms Collatz.Phase.correction_iff

#print axioms Collatz.Cut.shared_twelfth
#print axioms Collatz.Cut.translated_twelfth
#print axioms Collatz.Cut.joint_image_twelfth
#print axioms Collatz.Cut.inverse_budget
#print axioms Collatz.Cut.failed_start
#print axioms Collatz.Cut.moving_recover
#print axioms Collatz.Cut.moving_band
#print axioms Collatz.Cut.unconditional_band
#print axioms Collatz.Cut.subcritical_band
#print axioms Collatz.Cut.pad_shared
#print axioms Collatz.Cut.atCount_iff
#print axioms Collatz.Cut.prescribed_iff
#print axioms Collatz.Cut.three_fifths_iff

#print axioms Collatz.Cut.empty_when_short
#print axioms Collatz.Cut.uniform_excess
#print axioms Collatz.Cut.forced_excess
#print axioms Collatz.Cut.forced_three_fifths
#print axioms Collatz.Cut.moving_excess_iff

#print axioms Collatz.Cut.reduce_exact
#print axioms Collatz.Cut.endpoint_offset
#print axioms Collatz.Cut.moving_endpoint
#print axioms Collatz.Cut.residual_of_shared
#print axioms Collatz.Cut.resolved_endpoint
#print axioms Collatz.Cut.persistent
#print axioms Collatz.Cut.clean_interval
#print axioms Collatz.Cut.dirty_interval
#print axioms Collatz.Cut.slice_iff
#print axioms Collatz.Cut.schedule_iff
#print axioms Collatz.Cut.family_one
#print axioms Collatz.Cut.family_two

#print axioms Collatz.Cut.Tail.scalar
#print axioms Collatz.Cut.Tail.roots_bound
#print axioms Collatz.Cut.Tail.necessary
#print axioms Collatz.Cut.Tail.binary_inj
#print axioms Collatz.Cut.Tail.sum_bound
#print axioms Collatz.Cut.Tail.time_bound
#print axioms Collatz.Cut.Tail.count_bound_of_check
#print axioms Collatz.Cut.Tail.verified_count
#print axioms Collatz.Cut.Tail.density_bound
#print axioms Collatz.Cut.Tail.verified_density
#print axioms Collatz.Cut.Tail.density_clear
#print axioms Collatz.Cut.Tail.verified_clear
#print axioms Collatz.Cut.Tail.long_gaps
#print axioms Collatz.Cut.Tail.verified_gaps
#print axioms Collatz.Cut.Tail.all_gaps_iff

example (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ 16777217) :
    ∃ t, (fun x : ℕ => if x % 2 = 0 then x / 2 else 3*x+1)^[t] n = 1 :=
  Collatz.Drop.reaches_checked hn (by omega)

example (A K : ℕ) :
    ∃ s ≥ K, ∀ u ∈ Finset.Ico s (s+1505389), ∀ a : ℕ, 0 < a → a ≤ A →
      ∀ k : ℕ, Collatz.Cut.Clean a k (a+u) :=
  Collatz.Cut.Tail.checked_gaps A K

#print axioms Collatz.Drop.verified
#print axioms Collatz.Drop.checked_drop
#print axioms Collatz.Drop.reaches_checked
#print axioms Collatz.Drop.first_drop
#print axioms Collatz.Drop.twelve
#print axioms Collatz.Drop.cycle_bound
#print axioms Collatz.Drop.second_period

#print axioms Collatz.Cut.Tail.checked_count
#print axioms Collatz.Cut.Tail.checked_density
#print axioms Collatz.Cut.Tail.checked_clear
#print axioms Collatz.Cut.Tail.checked_gaps

#print axioms Collatz.Drop.certificate
#print axioms Collatz.Drop.sharp_components
#print axioms Collatz.Drop.sharp_contrast
#print axioms Collatz.Drop.density_interval
#print axioms Collatz.Drop.small_excess
#print axioms Collatz.Drop.paired_bounds
#print axioms Collatz.Drop.paired_gap_error
#print axioms Collatz.Drop.paired_gap_estimate
#print axioms Collatz.Drop.paired_gap_bounds
#print axioms Collatz.Drop.diagonal_bounds
#print axioms Collatz.Drop.diagonal_deficit
#print axioms Collatz.Drop.diagonal_extra

example (A K : ℕ) :
    ∃ s ≥ K, ∀ u ∈ Finset.Ico s (s+28397374), ∀ a : ℕ, 0 < a → a ≤ A →
      ∀ k y : ℕ, (y,a+u) ∈ Collatz.Cut.shared k (Collatz.Cut.ternary a k) →
        y = 3^u+1 ∨ y = 3^u+2 := by
  obtain ⟨s,hs,hh⟩ := Collatz.Cut.Tail.long_runs A K
  refine ⟨s,hs,?_⟩
  intro u hu a ha hA k y hy
  simpa only [Nat.add_sub_cancel_left] using hh u hu a ha hA k y hy

#print axioms Collatz.Cut.Tail.count_overlap
#print axioms Collatz.Cut.Tail.roots_strong
#print axioms Collatz.Cut.Tail.step_rows
#print axioms Collatz.Cut.Tail.check_one
#print axioms Collatz.Cut.Tail.check_two
#print axioms Collatz.Cut.Tail.mean_one
#print axioms Collatz.Cut.Tail.mean_two
#print axioms Collatz.Cut.Tail.progression
#print axioms Collatz.Cut.Tail.class_sum
#print axioms Collatz.Cut.Tail.all_classes
#print axioms Collatz.Cut.Tail.walk_bound
#print axioms Collatz.Cut.Tail.survives
#print axioms Collatz.Cut.Tail.moment_bound_of_survival
#print axioms Collatz.Cut.Tail.survival_count
#print axioms Collatz.Cut.Tail.survival_rate
#print axioms Collatz.Cut.Tail.four_price
#print axioms Collatz.Cut.Tail.survival_density
#print axioms Collatz.Cut.Tail.precise_rate
#print axioms Collatz.Cut.Tail.rare_residuals
#print axioms Collatz.Cut.Tail.frequent_runs
#print axioms Collatz.Cut.Tail.long_runs

open scoped Classical in
example :
    ∃ K : ℝ, 0 < K ∧ ∀ B > 0, ∀ X : ℕ,
      (((Finset.Icc 1 X).filter (fun n =>
        ∀ t, 19*t ≤ 3968 * (X.log2 + 1) → B <
          (fun m : ℕ => if m % 2 = 0 then m / 2 else 3 * m + 1)^[t] n)).card : ℝ) *
        (B:ℝ)^(500699/10000000:ℝ) ≤ K * X :=
  Collatz.Barrier.ordinary

example :
    1 - Real.binEntropy (Real.log 2 / Real.log 3) / Real.log 2 < 500699/10000000 :=
  Collatz.Barrier.strict_gain

#print axioms Collatz.Barrier.obstruction
#print axioms Collatz.Barrier.slide
#print axioms Collatz.Barrier.four_bits
#print axioms Collatz.Barrier.energy_residues
#print axioms Collatz.Barrier.triple
#print axioms Collatz.Barrier.triple_bound
#print axioms Collatz.Barrier.first_list
#print axioms Collatz.Barrier.middle_list
#print axioms Collatz.Barrier.outer
#print axioms Collatz.Barrier.atypical
#print axioms Collatz.Barrier.regular_rate
#print axioms Collatz.Barrier.slope
#print axioms Collatz.Barrier.offset_small
#print axioms Collatz.Barrier.has_block
#print axioms Collatz.Barrier.offset_append
#print axioms Collatz.Barrier.total_mod
#print axioms Collatz.Barrier.rounded_pair
#print axioms Collatz.Barrier.Shape.inputs_inj
#print axioms Collatz.Barrier.Shape.card_one
#print axioms Collatz.Barrier.regular_card
#print axioms Collatz.Barrier.stage
#print axioms Collatz.Barrier.Fast.uniform_avoidance
#print axioms Collatz.Barrier.entropy_cost
#print axioms Collatz.Barrier.shortcut_bound
#print axioms Collatz.Barrier.strict_gain
#print axioms Collatz.Barrier.ordinary

#print axioms Collatz.Barrier.uniform_prior
#print axioms Collatz.Barrier.Fast.uniform_landing
#print axioms Collatz.Barrier.limiting_landing
#print axioms Collatz.Barrier.mass_tail
#print axioms Collatz.Barrier.component_tail
#print axioms Collatz.Barrier.landing
#print axioms Collatz.Barrier.invariant

open scoped Classical in
example :
    ∃ K : ℝ, 0 < K ∧ ∀ B > 0, ∀ X : ℕ,
      (((Finset.Icc 1 X).filter (fun n =>
        ∀ t, 19*t ≤ 3968 * (X.log2 + 1) → B <
          (fun m : ℕ => if m % 2 = 0 then m / 2 else 3 * m + 1)^[t] n)).card : ℝ) *
        (B:ℝ)^(100631/2000000:ℝ) ≤ K * X :=
  Collatz.Barrier.Strong.ordinary

example :
    ∃ K : ℝ, 0 < K ∧ ∀ k s t : ℕ, 158*k ≤ 14*t →
      (((Finset.Ico s (s+2^k)).image fun n =>
        ((fun m : ℕ => if m % 2 = 0 then m/2 else (3*m+1)/2)^[t] n,
          Collatz.oddInputs t n)).card : ℝ) ≤ K*(19314502/10000000:ℝ)^k :=
  Collatz.Barrier.Strong.images

example :
    1 - Real.binEntropy (Real.log 2 / Real.log 3) / Real.log 2 + 1/3700 < 100631/2000000 :=
  Collatz.Barrier.Strong.strict_gain

#print axioms Collatz.Barrier.slide_general
#print axioms Collatz.Barrier.four_bits_sharp

#print axioms Collatz.Barrier.Strong.obstruction
#print axioms Collatz.Barrier.Strong.slide
#print axioms Collatz.Barrier.Strong.tall_of_blocked
#print axioms Collatz.Barrier.Strong.separated
#print axioms Collatz.Barrier.Strong.heights
#print axioms Collatz.Barrier.Strong.Tall.numerator
#print axioms Collatz.Barrier.Strong.middle_list
#print axioms Collatz.Barrier.Strong.first_list
#print axioms Collatz.Barrier.Strong.outer
#print axioms Collatz.Barrier.Strong.atypical
#print axioms Collatz.Barrier.Strong.regular_rate
#print axioms Collatz.Barrier.Strong.rounded_at
#print axioms Collatz.Barrier.Strong.Admissible.lists
#print axioms Collatz.Barrier.Strong.card_one
#print axioms Collatz.Barrier.Strong.regular_card
#print axioms Collatz.Barrier.Strong.uniform
#print axioms Collatz.Barrier.Strong.stage
#print axioms Collatz.Barrier.Strong.image_fast_rate
#print axioms Collatz.Barrier.Strong.entropy_upper
#print axioms Collatz.Barrier.Strong.image_gap
#print axioms Collatz.Barrier.Strong.trace_test
#print axioms Collatz.Barrier.Strong.Sharp.uniform_avoidance
#print axioms Collatz.Barrier.Strong.Sharp.uniform_landing
#print axioms Collatz.Barrier.Strong.terminal_compressed
#print axioms Collatz.Barrier.Strong.submass_compressed
#print axioms Collatz.Barrier.Strong.terminal_power_sum_of_order
#print axioms Collatz.Barrier.Strong.component_power_sum_of_order
#print axioms Collatz.Barrier.Strong.ordinary
#print axioms Collatz.Barrier.Strong.strict_gain
#print axioms Collatz.Barrier.Strong.landing
#print axioms Collatz.Barrier.Strong.images
#print axioms Collatz.Barrier.Strong.visits
#print axioms Collatz.Barrier.Strong.periodic
#print axioms Collatz.Barrier.Strong.traces
#print axioms Collatz.Barrier.Strong.mass_powers

#print axioms Collatz.Barrier.Strong.terminal_empirical
#print axioms Collatz.Barrier.Strong.component_empirical
#print axioms Collatz.Barrier.Strong.terminal_clocks
#print axioms Collatz.Barrier.Strong.flight_control
#print axioms Collatz.Barrier.Strong.paired_control

open Finset Filter Topology in
example (B : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ f : ℕ → ℝ, Collatz.Mean.Label B f →
      ∀ μ : ℝ, Tendsto (fun n => Collatz.Passage.avg n f) atTop (𝓝 μ) →
      ∀ z : ℂ, ‖z‖ = 1 → ‖∑ n ∈ range N, ((f n-μ:ℝ):ℂ)*z^n‖ ≤ ε*N :=
  Collatz.Additive.fourier B ε he

open Filter Topology Collatz.Clock in
example (t : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∃ i j k : ℕ, i+j+k=N ∧
      (0 < i ∧ ∃ s ≤ rounded 1 1 t (N+1), collatz^[s] i = 1) ∧
      (0 < j ∧ ∃ s ≤ rounded 1 1 t (N+1), collatz^[s] j = 1) ∧
      (0 < k ∧ ∃ s ≤ rounded 1 1 t (N+1), collatz^[s] k = 1) :=
  Collatz.Additive.early_basis t

open Filter Topology in
example {h : ℝ} (hd : Collatz.Mean.HasDensity Collatz.Reaches h) :
    Tendsto Collatz.Additive.test atTop (𝓝 ((h/2)^2*(1-h))) :=
  Collatz.Additive.test_limit hd

example :
    (∀ d L : ℕ, ∃ N ≥ L,
      d*2*Collatz.Additive.missedSplits N < (N+1)*(N+2)) ↔
      ∀ n : ℕ, 0 < n → ∃ t : ℕ, collatz^[t] n = 1 :=
  Collatz.Additive.integer_iff

#print axioms Collatz.Additive.dilate
#print axioms Collatz.Additive.Regular.prefix
#print axioms Collatz.Additive.energy
#print axioms Collatz.Additive.cross
#print axioms Collatz.Additive.find_small
#print axioms Collatz.Additive.Regular.fourier
#print axioms Collatz.Additive.fourier
#print axioms Collatz.Additive.progression_energy
#print axioms Collatz.Additive.progression_limit
#print axioms Collatz.Additive.progression_interval
#print axioms Collatz.Additive.clock_fourier
#print axioms Collatz.Additive.Approx.products
#print axioms Collatz.Additive.triple_bound
#print axioms Collatz.Additive.form_factor
#print axioms Collatz.Additive.three_sets
#print axioms Collatz.Additive.clock_ways
#print axioms Collatz.Additive.early_limit
#print axioms Collatz.Additive.early_basis
#print axioms Collatz.Additive.central_iff
#print axioms Collatz.Additive.mixed_limit
#print axioms Collatz.Additive.test_limit
#print axioms Collatz.Additive.test_iff
#print axioms Collatz.Additive.centerStep_eq
#print axioms Collatz.Additive.missedSplits_eq
#print axioms Collatz.Additive.integer_iff

#print axioms Collatz.Additive.boundary_example

open Collatz.Clock in
example (t z : ℝ) :
    Collatz.Mean.HasDensity (fun k => ∃ i j, i+j=k ∧
      (0 < i ∧ ∃ s ≤ rounded 1 1 t (k+1), collatz^[s] i = 1) ∧
      (0 < j ∧ ∃ s ≤ rounded 1 1 z (k+1), collatz^[s] j = 1)) 1 :=
  Collatz.Additive.early_pairs t z

open Filter Topology Finset in
example {h : ℝ} (hd : Collatz.Mean.HasDensity Collatz.Reaches h) :
    Tendsto (fun N : ℕ => (∑ k ∈ range N,
      |(Collatz.Additive.missedPairs k:ℝ) / ↑(k+1) - (h/2)*(1-h)|) / N) atTop (𝓝 0) :=
  Collatz.Additive.pairTest_limit hd

open Finset in
example :
    (∀ d : ℕ, ∃ D : ℕ, ∀ L : ℕ, ∃ N ≥ L,
      N < D * ((range N).filter fun k => d * Collatz.Additive.missedPairs k < k+1).card) ↔
      ∀ n : ℕ, 0 < n → ∃ t : ℕ, collatz^[t] n = 1 :=
  Collatz.Additive.pair_integer_iff

#print axioms Collatz.Additive.pair_form_factor
#print axioms Collatz.Additive.packed_rows
#print axioms Collatz.Additive.Nested.gap
#print axioms Collatz.Additive.Regular.diagonal
#print axioms Collatz.Additive.localGap_le
#print axioms Collatz.Additive.Regular.pair_mean
#print axioms Collatz.Additive.Regular.pair_limit
#print axioms Collatz.Additive.Regular.pair_profile
#print axioms Collatz.Additive.pair_clock
#print axioms Collatz.Additive.pair_clock_mixed
#print axioms Collatz.Additive.early_pairs
#print axioms Collatz.Additive.pairTest_eq
#print axioms Collatz.Additive.pairTest_limit
#print axioms Collatz.Additive.fewPairs_dichotomy
#print axioms Collatz.Additive.pair_integer_iff
#print axioms Collatz.Additive.pair_example

#print axioms Collatz.Additive.pair_boundary

open scoped Classical in
example : ∃ K : ℝ, 0 < K ∧ ∀ B : ℕ, 0 < B → ∀ X : ℕ,
    (((Finset.Icc 1 X).filter fun n => ∀ j : ℕ, 84*j ≤ 8768*(X.log2+1) →
      B < (fun m : ℕ => if m % 2 = 0 then m/2 else 3*m+1)^[j] n).card:ℝ) *
      (B:ℝ)^(1271/25000:ℝ) ≤ K * X :=
  Collatz.Barrier.Strong.Y.descent

example : ∃ K : ℝ, 0 < K ∧ ∀ k s t : ℕ, 998*k ≤ 121*t →
    (((Finset.Ico s (s+2^k)).image fun n =>
      (Collatz.shortcut^[t] n, Collatz.oddInputs t n)).card:ℝ) ≤
      K*(1930748/1000000:ℝ)^k :=
  Collatz.Barrier.Strong.Y.images

#print axioms Collatz.Trit.square_bound
#print axioms Collatz.Trit.main_step
#print axioms Collatz.Trit.aux_step
#print axioms Collatz.Trit.all_lifts
#print axioms Collatz.Trit.pair_square
#print axioms Collatz.Trit.four_le
#print axioms Collatz.Trit.energy
#print axioms Collatz.Trit.cost

#print axioms Collatz.Barrier.Strong.X.uniform
#print axioms Collatz.Barrier.Strong.X.ordinary
#print axioms Collatz.Barrier.Strong.X.earlier_clocks

#print axioms Collatz.Barrier.Strong.Y.separated
#print axioms Collatz.Barrier.Strong.Y.uniform
#print axioms Collatz.Barrier.Strong.Y.descent
#print axioms Collatz.Barrier.Strong.Y.deadlines
#print axioms Collatz.Barrier.Strong.Y.avoidance
#print axioms Collatz.Barrier.Strong.Y.landing
#print axioms Collatz.Barrier.Strong.Y.images
#print axioms Collatz.Barrier.Strong.Y.traces
#print axioms Collatz.Barrier.Strong.Y.visits
#print axioms Collatz.Barrier.Strong.Y.periodic
#print axioms Collatz.Barrier.Strong.Y.strict_gain
#print axioms Collatz.Barrier.Strong.Y.powers
#print axioms Collatz.Barrier.Strong.Y.flight_control
#print axioms Collatz.Barrier.Strong.Y.paired_control

open scoped Classical in
example : ∃ K : ℝ, 0 < K ∧ ∀ B : ℕ, 0 < B → ∀ X : ℕ,
    (((Finset.Icc 1 X).filter fun n => ∀ j : ℕ, 84*j ≤ 7535*(X.log2+1) →
      B < (fun m : ℕ => if m % 2 = 0 then m/2 else 3*m+1)^[j] n).card:ℝ) *
      (B:ℝ)^(1031/20000:ℝ) ≤ K * X :=
  Collatz.Barrier.Strong.Sym.descent

example : ∃ K : ℝ, 0 < K ∧ ∀ k s t : ℕ, 239*k ≤ 32*t →
    (((Finset.Ico s (s+2^k)).image fun n =>
      (Collatz.shortcut^[t] n, Collatz.oddInputs t n)).card:ℝ) ≤
      K*(1929796/1000000:ℝ)^k :=
  Collatz.Barrier.Strong.Sym.images

#print axioms Collatz.Barrier.Strong.Pade.large_divisor_general
#print axioms Collatz.Barrier.Strong.Pade.symmetric_factor
#print axioms Collatz.Barrier.Strong.Pade.symmetric_divisor

#print axioms Collatz.Barrier.Strong.Z.full_slide

#print axioms Collatz.Barrier.Strong.Sym.full_slide
#print axioms Collatz.Barrier.Strong.Sym.separate
#print axioms Collatz.Barrier.Strong.Sym.priced
#print axioms Collatz.Barrier.Strong.Sym.uniform
#print axioms Collatz.Barrier.Strong.Sym.descent
#print axioms Collatz.Barrier.Strong.Sym.deadlines
#print axioms Collatz.Barrier.Strong.Sym.avoidance
#print axioms Collatz.Barrier.Strong.Sym.landing
#print axioms Collatz.Barrier.Strong.Sym.images
#print axioms Collatz.Barrier.Strong.Sym.traces
#print axioms Collatz.Barrier.Strong.Sym.trace_saving
#print axioms Collatz.Barrier.Strong.Sym.visits
#print axioms Collatz.Barrier.Strong.Sym.periodic
#print axioms Collatz.Barrier.Strong.Sym.strict_gain
#print axioms Collatz.Barrier.Strong.Sym.powers
#print axioms Collatz.Barrier.Strong.Sym.flight_control
#print axioms Collatz.Barrier.Strong.Sym.paired_control

#print axioms Collatz.Barrier.Strong.Sym.mass_tail
#print axioms Collatz.Barrier.Strong.Sym.tags_card
#print axioms Collatz.Barrier.Strong.Sym.component_tail
#print axioms Collatz.Barrier.Strong.Sym.terminal_compressed

example : ∀ᶠ D : ℕ in Filter.atTop, ∀ n : ℕ,
    ∃ x y : ℕ, n ≤ x ∧ x < n+D ∧ n ≤ y ∧ y < n+D ∧ x ≠ y ∧
      (∀ i : ℕ, Collatz.shortcut^[i] x = Collatz.shortcut^[i] y ∨
        Collatz.shortcut^[i] x = 1 →
        41.677647*Real.log D < i ∧ 25.385428*Real.log D < Collatz.oddInputs i x) ∧
      (∀ i : ℕ, (fun m : ℕ => if m % 2 = 0 then m/2 else 3*m+1)^[i] x =
        (fun m : ℕ => if m % 2 = 0 then m/2 else 3*m+1)^[i] y ∨
        (fun m : ℕ => if m % 2 = 0 then m/2 else 3*m+1)^[i] x = 1 →
        67.063075*Real.log D < i) :=
  Collatz.Carry.Forced.simultaneous

#print axioms Collatz.Carry.Forced.padded
#print axioms Collatz.Carry.Forced.block
#print axioms Collatz.Carry.Forced.repeat_block
#print axioms Collatz.Carry.Forced.patch
#print axioms Collatz.Carry.Forced.all_windows
#print axioms Collatz.Carry.Forced.explicit_windows
#print axioms Collatz.Carry.Forced.Contains.apart
#print axioms Collatz.Carry.Forced.simultaneous
#print axioms Collatz.Carry.Forced.mergers
#print axioms Collatz.Carry.Forced.visits

#print axioms Collatz.Carry.Forced.Contains.after_delete
#print axioms Collatz.Carry.Forced.deletions
#print axioms Collatz.Carry.Forced.Contains.propagate

example {κ c : ℝ} (hk : 1 < κ) (he : Collatz.Carry.entropy κ = Real.log 3) :
    (∃ j t : ℕ, 0 < j ∧ ∀ᶠ y : ℕ in Filter.atTop, y%3 ≠ 0 →
      ∃ x : ℕ, x%3 ≠ 0 ∧ Collatz.shortcut^[t] x = y ∧ Collatz.oddInputs t x = j ∧
        2^t * Collatz.shortcut^[t] x - 3^(Collatz.oddInputs t x)*x < 2^⌊c*j⌋₊) ↔ κ < c :=
  Collatz.Carry.Forced.threshold hk he

example {κ c : ℝ} (hk : 1 < κ) (he : Collatz.Carry.entropy κ = Real.log 3) (hc : κ < c) :
    ∀ᶠ j : ℕ in Filter.atTop, ∀ t m : ℕ, ⌊c*j⌋₊ ≤ min t m → ∀ y : ℕ, y%3 ≠ 0 →
      ∃ x : ℕ, x%3 ≠ 0 ∧ Collatz.shortcut^[t] x = y ∧ Collatz.oddInputs t x = j ∧
        2^t * Collatz.shortcut^[t] x - 3^(Collatz.oddInputs t x)*x < 2^m :=
  Collatz.Carry.Forced.sufficient hk he hc

example (j m : ℕ) :
    Collatz.Carry.Forced.check j m = true ↔
    ∃ t : ℕ, ∀ᶠ y : ℕ in Filter.atTop, y%3 ≠ 0 →
      ∃ x : ℕ, x%3 ≠ 0 ∧ Collatz.shortcut^[t] x = y ∧ Collatz.oddInputs t x = j ∧
        2^t * Collatz.shortcut^[t] x - 3^(Collatz.oddInputs t x)*x < 2^m :=
  (Collatz.Carry.Forced.check_iff j m).trans (Collatz.Carry.Forced.bits_iff_some_time j m)

#print axioms Collatz.Carry.Forced.from_orbit
#print axioms Collatz.Carry.Forced.within_iff
#print axioms Collatz.Carry.Forced.necessary
#print axioms Collatz.Carry.Forced.table_bound
#print axioms Collatz.Carry.Forced.sufficient
#print axioms Collatz.Carry.Forced.threshold
#print axioms Collatz.Carry.Forced.Test.later
#print axioms Collatz.Carry.Forced.test_iff_tail
#print axioms Collatz.Carry.Forced.worst_le_bits
#print axioms Collatz.Carry.Forced.bits_limit
#print axioms Collatz.Carry.Forced.bits_iff_some_time
#print axioms Collatz.Carry.Forced.check_iff
#print axioms Collatz.Carry.Forced.Near.locate
#print axioms Collatz.Carry.Forced.propagate
#print axioms Collatz.Carry.Forced.propagate_checked

open Finset Collatz.Carry Collatz.Carry.Forced in
open scoped Classical in
example {N : ℕ} (h : 0 < N) :
    N < 554 * ((range N).filter fun i => bitsNeeded (i+1) ≤ worst (i+1)+6).card :=
  six_bits h

#print axioms Collatz.Carry.Forced.first_gap
#print axioms Collatz.Carry.Forced.cost_step
#print axioms Collatz.Carry.Forced.controlled
#print axioms Collatz.Carry.Forced.bits_of_allowance
#print axioms Collatz.Carry.Forced.six_of_small
#print axioms Collatz.Carry.Forced.six_bits

open scoped Classical in
example : ∃ K : ℝ, 0 < K ∧ ∀ B : ℕ, 0 < B → ∀ X : ℕ,
    (((Finset.Icc 1 X).filter fun n => ∀ j : ℕ, 84*j ≤ 7672*(X.log2+1) →
      B < (fun m : ℕ => if m % 2 = 0 then m/2 else 3*m+1)^[j] n).card:ℝ) *
      (B:ℝ)^(5201/100000:ℝ) ≤ K * X :=
  Collatz.Barrier.Strong.Factor.descent

example : ∃ K : ℝ, 0 < K ∧ ∀ k s t : ℕ, 3821*k ≤ 503*t →
    (((Finset.Ico s (s+2^k)).image fun n =>
      (Collatz.shortcut^[t] n, Collatz.oddInputs t n)).card:ℝ) ≤
      K*(1929178/1000000:ℝ)^k :=
  Collatz.Barrier.Strong.Factor.images

open scoped Classical in
example : ∃ K : ℝ, 0 < K ∧ ∀ B : ℕ, 0 < B → ∀ X : ℕ,
    (((Finset.Icc 1 X).filter fun n => ∀ j : ℕ, 84*j ≤ 15344*(X.log2+1) →
      B < (fun m : ℕ => if m % 2 = 0 then m/2 else 3*m+1)^[j] n).card:ℝ) *
      (B:ℝ)^(5228/100000:ℝ) ≤ K * X :=
  Collatz.Barrier.Strong.Factor.Tight.descent

example : ∃ K : ℝ, 0 < K ∧ ∀ k s t : ℕ, 6333*k ≤ 503*t →
    (((Finset.Ico s (s+2^k)).image fun n =>
      (Collatz.shortcut^[t] n, Collatz.oddInputs t n)).card:ℝ) ≤
      K*(1928814/1000000:ℝ)^k :=
  Collatz.Barrier.Strong.Factor.Tight.images

#print axioms Collatz.Barrier.Strong.Factor.row1
#print axioms Collatz.Barrier.Strong.Factor.row2
#print axioms Collatz.Barrier.Strong.Factor.row3
#print axioms Collatz.Barrier.Strong.Factor.row4
#print axioms Collatz.Barrier.Strong.Factor.Euler.eval_eq
#print axioms Collatz.Barrier.Strong.Factor.Euler.packLow_eq
#print axioms Collatz.Barrier.Strong.Factor.Euler.packHigh_eq
#print axioms Collatz.Barrier.Strong.Factor.Euler.row1
#print axioms Collatz.Barrier.Strong.Factor.Euler.row2
#print axioms Collatz.Barrier.Strong.Factor.Euler.row3
#print axioms Collatz.Barrier.Strong.Factor.Euler.row4
#print axioms Collatz.Barrier.Strong.Factor.charged_obstruction
#print axioms Collatz.Barrier.Strong.Factor.full_slide
#print axioms Collatz.Barrier.Strong.Factor.separate
#print axioms Collatz.Barrier.Strong.Factor.priced
#print axioms Collatz.Barrier.Strong.Factor.uniform
#print axioms Collatz.Barrier.Strong.Factor.avoidance
#print axioms Collatz.Barrier.Strong.Factor.descent
#print axioms Collatz.Barrier.Strong.Factor.deadlines
#print axioms Collatz.Barrier.Strong.Factor.landing
#print axioms Collatz.Barrier.Strong.Factor.powers
#print axioms Collatz.Barrier.Strong.Factor.paired_control
#print axioms Collatz.Barrier.Strong.Factor.flight_control
#print axioms Collatz.Barrier.Strong.Factor.images
#print axioms Collatz.Barrier.Strong.Factor.image_gap
#print axioms Collatz.Barrier.Strong.Factor.traces
#print axioms Collatz.Barrier.Strong.Factor.visits
#print axioms Collatz.Barrier.Strong.Factor.periodic

#print axioms Collatz.Barrier.Strong.Factor.Tight.priced
#print axioms Collatz.Barrier.Strong.Factor.Tight.avoidance
#print axioms Collatz.Barrier.Strong.Factor.Tight.descent
#print axioms Collatz.Barrier.Strong.Factor.Tight.landing
#print axioms Collatz.Barrier.Strong.Factor.Tight.powers
#print axioms Collatz.Barrier.Strong.Factor.Tight.paired_control
#print axioms Collatz.Barrier.Strong.Factor.Tight.flight_control
#print axioms Collatz.Barrier.Strong.Factor.Tight.images
#print axioms Collatz.Barrier.Strong.Factor.Tight.image_gap
#print axioms Collatz.Barrier.Strong.Factor.Tight.traces
#print axioms Collatz.Barrier.Strong.Factor.Tight.visits
#print axioms Collatz.Barrier.Strong.Factor.Tight.periodic

#print axioms Collatz.Barrier.Strong.Factor.Tight.terminal_compressed
#print axioms Collatz.Barrier.Strong.Factor.Tight.submass_compressed
#print axioms Collatz.Barrier.Strong.Factor.Tight.power_sums

example (A : ℕ) : (∀ d N : ℕ, ∃ L ≥ N,
    d * Collatz.PowerList.tally (723*(L+5)/100) (List.range (A*Nat.sqrt L+1)) (2^L) < 2^L) ↔
    ∀ n : ℕ, 0 < n → ∃ k : ℕ, (fun m : ℕ => if m % 2 = 0 then m/2 else 3*m+1)^[k] n = 1 :=
  Collatz.PowerList.integer_iff A

#print axioms Collatz.PowerList.all_bits
#print axioms Collatz.PowerList.bounds
#print axioms Collatz.PowerList.size
#print axioms Collatz.PowerList.strict
#print axioms Collatz.PowerList.scaled
#print axioms Collatz.PowerList.preimage
#print axioms Collatz.PowerList.aligned
#print axioms Collatz.PowerList.transfer
#print axioms Collatz.PowerList.fixed_span
#print axioms Collatz.PowerList.block_le
#print axioms Collatz.PowerList.critical_transfer
#print axioms Collatz.PowerList.conjecture
#print axioms Collatz.PowerList.test_iff
#print axioms Collatz.PowerList.tally_eq
#print axioms Collatz.PowerList.none_le
#print axioms Collatz.PowerList.tally_le
#print axioms Collatz.PowerList.steps_eq
#print axioms Collatz.PowerList.eventual
#print axioms Collatz.PowerList.list_iff
#print axioms Collatz.PowerList.integer_iff

open Collatz Collatz.Carry Collatz.Carry.Forced in
example (N : ℕ) (hN : 0 < N) :
    N < 59 * count (fun j => bitsNeeded j ≤ worst j + 4) N ∧
    N < 2373 * count (fun j => bitsNeeded j ≤ worst j + 3) N :=
  ⟨four_bits_count hN,three_bits hN⟩

open Collatz Collatz.Carry Collatz.Carry.Forced in
example (N : ℕ) (hN : 0 < N) :
    N < 2373 * count (fun j => ∀ t : ℕ, worst j + 3 ≤ t →
      ∀ y : ℕ, y%3 ≠ 0 → ∃ x : ℕ, x%3 ≠ 0 ∧ shortcut^[t] x = y ∧
        oddInputs t x = j ∧ Barrier.offset t x < 2^(worst j+3)) N :=
  three_uniform hN

#print axioms Collatz.Carry.Forced.short_tail
#print axioms Collatz.Carry.Forced.controlled_twice
#print axioms Collatz.Carry.Forced.bits_of_envelope
#print axioms Collatz.Carry.Forced.four_of_small
#print axioms Collatz.Carry.Forced.cost_strict
#print axioms Collatz.Carry.Forced.cost_one
#print axioms Collatz.Carry.Forced.cost_lower
#print axioms Collatz.Carry.Forced.save_one
#print axioms Collatz.Carry.Forced.save_two
#print axioms Collatz.Carry.Forced.save_three
#print axioms Collatz.Carry.Forced.paired_two
#print axioms Collatz.Carry.Forced.paired_one
#print axioms Collatz.Carry.Forced.cost_three
#print axioms Collatz.Carry.Forced.path_sound
#print axioms Collatz.Carry.Forced.cost_five
#print axioms Collatz.Carry.Forced.cost_rate
#print axioms Collatz.Carry.Forced.dyadic_step
#print axioms Collatz.Carry.Forced.dyadic_mono
#print axioms Collatz.Carry.Forced.dyadic_scale
#print axioms Collatz.Carry.Forced.dyadic_iter
#print axioms Collatz.Carry.Forced.dyadic_count
#print axioms Collatz.Carry.Forced.four_price
#print axioms Collatz.Carry.Forced.four_bits
#print axioms Collatz.Carry.Forced.four_bits_count
#print axioms Collatz.Carry.Forced.compatible_gap
#print axioms Collatz.Carry.Forced.adjacent_slack
#print axioms Collatz.Carry.Forced.controlled_pair
#print axioms Collatz.Carry.Forced.three_of_small
#print axioms Collatz.Carry.Forced.Three.checked_prefix
#print axioms Collatz.Carry.Forced.Three.restart
#print axioms Collatz.Carry.Forced.Three.step_bad
#print axioms Collatz.Carry.Forced.Three.step_good
#print axioms Collatz.Carry.Forced.Three.upper
#print axioms Collatz.Carry.Forced.three_bits
#print axioms Collatz.Carry.Forced.three_uniform

example :
    (∀ a : ℕ, 1 ≤ a → ∃ m k : ℕ, a ≤ m ∧
      2^(a*m) * Collatz.PowerList.tally k (List.range (m^2+1)) (2^(m^3)) < 2^(m^3)) ↔
    ∀ n : ℕ, 0 < n → ∃ k : ℕ, (fun m : ℕ => if m % 2 = 0 then m/2 else 3*m+1)^[k] n = 1 :=
  Collatz.PowerList.cubic_iff

example :
    ∃ D₀ : ℕ, 0 < D₀ ∧ ∀ D ≥ D₀,
      (∀ N : ℕ, ∃ m ≥ N, ∃ k : ℕ,
        2^m * Collatz.PowerList.tally k (List.range (m^2/D+1)) (2^(m^3)) < 2^(m^3)) ↔
      ∀ n : ℕ, 0 < n → ∃ k : ℕ,
        (fun m : ℕ => if m % 2 = 0 then m/2 else 3*m+1)^[k] n = 1 :=
  Collatz.PowerList.some_cutoff

#print axioms Collatz.PowerList.extra_le_iff
#print axioms Collatz.PowerList.extra_iff_tail
#print axioms Collatz.PowerList.extra_strict
#print axioms Collatz.PowerList.extra_limit
#print axioms Collatz.PowerList.cost_bounds
#print axioms Collatz.PowerList.transfer_aligned
#print axioms Collatz.PowerList.InBand.locate
#print axioms Collatz.PowerList.mem_bands
#print axioms Collatz.PowerList.bands_length
#print axioms Collatz.PowerList.failures_eq
#print axioms Collatz.PowerList.failures_map
#print axioms Collatz.PowerList.Admissible.transfer
#print axioms Collatz.PowerList.list_constants
#print axioms Collatz.PowerList.failures_zero
#print axioms Collatz.PowerList.width_scale
#print axioms Collatz.PowerList.small_scale
#print axioms Collatz.PowerList.full_scale
#print axioms Collatz.PowerList.ListLower.cubic
#print axioms Collatz.PowerList.rate_iff
#print axioms Collatz.PowerList.small_iff
#print axioms Collatz.PowerList.cubic_rate
#print axioms Collatz.PowerList.cubic_list_iff
#print axioms Collatz.PowerList.cubic_iff
#print axioms Collatz.PowerList.fixed_of_constant
#print axioms Collatz.PowerList.small_list_iff
#print axioms Collatz.PowerList.trimmed_iff
#print axioms Collatz.PowerList.cutoff_iff
#print axioms Collatz.PowerList.some_cutoff

#print axioms Collatz.Mode.compatible
#print axioms Collatz.Mode.cut_id
#print axioms Collatz.Mode.split
#print axioms Collatz.Mode.mem_grid
#print axioms Collatz.Mode.prob
#print axioms Collatz.Mode.restricted_grid
#print axioms Collatz.Mode.loss_nonneg
#print axioms Collatz.Mode.loss_sum
#print axioms Collatz.Mode.loss_limit
#print axioms Collatz.Mode.restricted_high

#print axioms Collatz.Barrier.Strong.Factor.Six.Fast.priced
#print axioms Collatz.Barrier.Strong.Factor.Six.Tight.priced
#print axioms Collatz.Barrier.Strong.Factor.Six.Fast.descent
#print axioms Collatz.Barrier.Strong.Factor.Six.Tight.descent
#print axioms Collatz.Barrier.Strong.Factor.Six.earlier_clocks
#print axioms Collatz.Barrier.Strong.Factor.Six.Tight.landing
#print axioms Collatz.Barrier.Strong.Factor.Six.Tight.powers
#print axioms Collatz.Barrier.Strong.Factor.Six.Tight.flight_control
#print axioms Collatz.Barrier.Strong.Factor.Six.Tight.paired_control
#print axioms Collatz.Barrier.Strong.Factor.Six.Tight.mass_tail
#print axioms Collatz.Barrier.Strong.Factor.Six.Tight.component_tail
#print axioms Collatz.Barrier.Strong.Factor.Six.Tight.tags_card
#print axioms Collatz.Barrier.Strong.Factor.Six.Tight.labels_card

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
