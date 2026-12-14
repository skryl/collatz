import ComponentDensity.Input
import ComponentDensity.Harmonic
import ComponentDensity.LogRate
import ComponentDensity.IteratedRate

/-!
# Positive density inside the three-node Collatz hypergraph

The main statements have no hypotheses on the existence or number
of components. A starting block of length L+1 uses offsets 0 through L.
-/
namespace Collatz

/-- The timed blocks are disjoint, lie entirely in the relative window
and have their first term in the requested progression. -/
theorem timed_packing {t : ℕ} (ht : t%3≠0)
    (L m r d : ℕ) (hm : 0<m) (hd : 0<d) :
    ∃ B, Packed L m r d (TimedRun t L B) :=
  delivery_packed (by omega) (log_unit_targets ht) L m r d hm hd

/-- Exact fixed-time merger criterion, with the additional requirement
of reaching one prescribed unit target at a common logarithmic time. -/
theorem timed_automatic_iff {A : ℕ → Prop} {base t : ℕ} (hbase : 1<base)
    (hA : EventuallyAutomatic base A) (ht : t%3≠0) (L x m : ℕ) (a b : ℕ → ℕ)
    (hm : 0<m) (ha : ∀ i, i<L → 0<a i) :
    (∃ B, LowerDensity (fun k => 0<k ∧ A k ∧ TimedFamily t L x m a b B k)) ↔
    UpperDensity A ∧ ∀ i, i<L → Compatible (a i) m := by
  constructor
  · rintro ⟨B,H⟩
    exact synchronization_necessary (L := L) (x := x) (m := m) (b := b) (B := B)
      (H.upper.mono (fun _ h => ⟨h.2.1,h.2.2.1⟩))
  · rintro ⟨hd,hc⟩
    exact delivery_family (by omega) (log_unit_targets ht)
      (automatic_frequent hbase hA hd) L x m a b hm ha hc

/-- Every surviving component with a unit has many whole blocks.
The paths witnessing membership stay entirely above the cutoff. -/
theorem Rich.packed {N x : ℕ} (h : Rich N x) (L m r d : ℕ) (hm : 0<m) (hd : 0<d) :
    Packed L m r d (fun u => ∀ i, i≤L → Tail N x (u+i)) := by
  obtain ⟨a,_,hu,hs,ht⟩ := h.target
  obtain ⟨_,H⟩ := timed_packing (t := a) (by omega) L m r d hm hd
  exact H.mono (fun _ g i hi => ht.trans (hs.tail (g.reaches i hi)).symm)

theorem component_packing {x : ℕ} (hx : 0<x) (L m r d : ℕ) (hm : 0<m) (hd : 0<d) :
    Packed L m r d (fun u => ∀ i, i≤L → Linked x (u+i)) :=
  ((rich_zero hx).packed L m r d hm hd).mono (fun _ g i hi => (g i hi).linked)

/-- The thin rays are the only zero-density surviving components. -/
theorem rich_iff_dense {N x : ℕ} (hx : N<x) :
    Rich N x ↔ LowerDensity (Tail N x) := by
  constructor
  · intro h
    have H := (h.packed 0 1 0 1 (by decide) (by decide)).lower (by decide)
    exact H.mono (fun _ g => g 0 (by decide))
  · exact fun h => rich_of_upper hx h.upper

theorem component_positive {x : ℕ} (hx : 0<x) : LowerDensity (Linked x) :=
  ((rich_iff_dense hx).mp (rich_zero hx)).mono (fun _ h => h.linked)

theorem Rich.sample_density {N x : ℕ} (h : Rich N x) {A : ℕ → Prop}
    (hA : FrequentIntervals A) (L m r : ℕ) (hm : 0<m) :
    LowerDensity (fun k => 0<k ∧ A k ∧ ∀ i, i≤L → Tail N x (r+m*k+i)) := by
  obtain ⟨a,_,hu,hs,ht⟩ := h.target
  obtain ⟨_,H⟩ := delivery_sample (t := a) (by omega) (log_unit_targets (by omega)) hA L m r hm
  refine H.mono ?_
  rintro k ⟨hk,hk',he⟩
  exact ⟨hk,hk',fun i hi => ht.trans (hs.tail (TimedRun.reaches he i hi)).symm⟩

theorem automatic_component_density {A : ℕ → Prop} {b x : ℕ} (hb : 1<b)
    (ha : EventuallyAutomatic b A) (hd : UpperDensity A) (hx : 0<x)
    (L m r : ℕ) (hm : 0<m) :
    LowerDensity (fun k => 0<k ∧ A k ∧ ∀ i, i≤L → Linked x (r+m*k+i)) := by
  have H := (rich_zero hx).sample_density (automatic_frequent hb ha hd) L m r hm
  exact H.mono (fun _ h => ⟨h.1,h.2.1,fun i hi => (h.2.2 i hi).linked⟩)

/-- If the root escapes, every component contains linearly many copies
of its radius-R ball in every sufficiently large relative interval.
Each copy can anchor a disjoint block of L+1 vertices in that component. -/
theorem escaping_packing {x y : ℕ} (hx : 0<x) (he : Escapes x) (hy : 0<y)
    (R L m d : ℕ) (hm : 0<m) (hd : 0<d) :
    Packed L m x d (fun z => SameBall R x z ∧ ∀ i, i≤L → Linked y (z+i)) := by
  let D := 2*R+2
  let p := 6^(D+2*D)
  have hp : 0<p := Nat.pow_pos (by decide)
  have H := component_packing hy L (m*p) x d (Nat.mul_pos hm hp) hd
  apply H.filter_stride (LocalBound (2*D))
  intro k hk hb
  have nr : NoRepeatThrough (2*D) x := fun i j _ _ => no_repeat_iff_escapes.mpr he i j
  have hm' : x%p=(x+m*p*k)%p := by
    rw [Nat.mul_comm m p,Nat.mul_assoc,Nat.add_mul_mod_self_left]
  exact ⟨(matching_of_no_repeat hx (by omega) nr (no_repeat_large hk) hm').balls hx,hb⟩

theorem escapes_iff_dense_copies {x : ℕ} (hx : 0<x) :
    Escapes x ↔ ∀ R y, 0<y → LowerDensity (fun z => SameBall R x z ∧ Linked y z) := by
  constructor
  · intro he R y hy
    have H := (escaping_packing hx he hy R 0 1 1 (by decide) (by decide)).lower (by decide)
    exact H.mono (fun _ h => ⟨h.1,h.2 0 (by decide)⟩)
  · intro h
    apply (escapes_iff_recurrent hx).mpr
    intro r K
    obtain ⟨y,hy,hb,_⟩ := (h r 1 (by decide)).unbounded K
    exact ⟨y,hy,hb⟩

/-- A rule guessing an invariant label makes errors on a positive
lower density of all indices, even after imposing a same-base mask.
At each counted index every position in the block contradicts the guess. -/
theorem dense_prediction_errors {A P S : ℕ → Prop} {b N x y : ℕ} (hb : 1<b)
    (ha : EventuallyAutomatic b A) (hd : UpperDensity A) (hp : EventuallyAutomatic b P)
    (hs : TailInvariant N S) (hx : Rich N x) (hy : Rich N y) (hsx : S x) (hsy : ¬ S y)
    (L m r : ℕ) (hm : 0<m) : LowerDensity (BlockError A P S L m r) := by
  rcases predicted_cell hb ha hd hp with h|h
  · refine (hy.sample_density h L m r hm).mono ?_
    rintro k ⟨hk,⟨hA,hP⟩,he⟩
    exact ⟨hk,hA,fun i hi =>
      iff_of_false (fun e => hsy (((he i hi).iff_of hs).mpr e)) (fun e => e hP)⟩
  · refine (hx.sample_density h L m r hm).mono ?_
    rintro k ⟨hk,⟨hA,hP⟩,he⟩
    exact ⟨hk,hA,fun i hi => iff_of_true (((he i hi).iff_of hs).mp hsx) hP⟩

/-- A single fixed automaton and an unbounded sequence of cutoffs
with vanishing error rate suffice. The error estimate is open. -/
theorem conjecture_iff_sparse_errors {A : ℕ → Prop} {b : ℕ} (hb : 1<b)
    (ha : EventuallyAutomatic b A) (hd : UpperDensity A) (L m r : ℕ) (hm : 0<m) :
    Conjecture ↔ ∃ P, EventuallyAutomatic b P ∧
      ¬ LowerDensity (BlockError A P (fun x => Reaches x 1) L m r) := by
  constructor
  · intro h
    refine ⟨fun _ => True,automatic_all b,?_⟩
    intro H
    obtain ⟨k,hk,_,_,he⟩ := H.unbounded 0
    exact (he 0 (by omega)).mp (h _ (by have := Nat.mul_pos hm hk; omega)) trivial
  · rintro ⟨P,hP,H⟩ y hy
    apply Classical.byContradiction
    intro hn
    have hs : TailInvariant 0 (fun x => Reaches x 1) := fun x hx _ => reaches_one_invariant x hx
    exact H (dense_prediction_errors hb ha hd hP hs (rich_zero (by decide : 0<1))
      (rich_zero hy) .refl hn L m r hm)

/-- One application of the packing theorem is enough to supply the
hypothesis for the elementary consecutive-label criterion. -/
theorem three_block_density : ThreeBlockDensity := by
  intro x hx
  have h := (component_packing hx 2 1 0 1 (by decide) (by decide)).lower (by decide)
  exact h.mono (fun _ e => ⟨e 0 (by decide),e 1 (by decide),e 2 (by decide)⟩)

theorem conjecture_iff_consecutive : Conjecture ↔ HarmonicFinite Exceptional :=
  harmonic_criterion three_block_density

/-- A rank exception at n means that the minimum deficit over finite
supersets of n,n+1,n+2 differs from two. Even a summable exceptional
set would force the full conjecture. -/
theorem conjecture_iff_harmonic_rank :
    Conjecture ↔ Summable (reciprocal Exceptional) :=
  conjecture_iff_consecutive.trans (harmonicFinite_iff _)

/-- No proper invariant cut has a harmonically small boundary along
the ordinary integer line. -/
theorem harmonic_cut {S : ℕ → Prop} (hs : Invariant S) {x y : ℕ}
    (hx : 0<x) (hy : 0<y) (h₁ : S x) (h₂ : ¬ S y) :
    ¬ Summable (reciprocal (Changes S)) := by
  have hp : LowerDensity S :=
    (component_positive hx).mono (fun _ h => (h.iff_of_invariant hs).mp h₁)
  have hn : LowerDensity (fun z => ¬ S z) :=
    (component_positive hy).mono (fun _ h e => h₂ ((h.iff_of_invariant hs).mpr e))
  exact fun h => harmonic_changes hs hp hn ((harmonicFinite_iff _).mpr h)

theorem conjecture_iff_harmonic_switches :
    Conjecture ↔ Summable (reciprocal (Changes (fun n => Reaches n 1))) := by
  constructor
  · intro h
    apply (harmonicFinite_iff _).mp
    exact harmonic_at_zero (fun n hn g => g (iff_of_true (h n hn) (h (n+1) (by omega))))
  · intro h x hx
    exact Classical.byContradiction fun hn => harmonic_cut reaches_one_invariant
      (by decide : 0<1) hx .refl hn h

theorem all_components_dense : DenseComponents := fun _ hx => component_positive hx

/-- The exceptional set of this test has zero upper Banach density
unconditionally. It uses only odd ranks computed at even starts. -/
theorem conjecture_iff_even_rank :
    Conjecture ↔ Summable (reciprocal ParityTest) :=
  (parity_criterion all_components_dense).trans (harmonicFinite_iff _)

theorem conjecture_iff_odd_rank :
    Conjecture ↔ Summable (reciprocal OddRank) := by
  rw [← harmonicFinite_iff]
  constructor
  · intro h
    apply harmonic_at_zero
    rintro n hn ⟨r,hr,ho⟩
    have he := hr.unique (conjecture_iff_rank_two.mp h n (n+1) (n+2) hn
      (by omega) (by omega) (by omega) (by omega) (by omega))
    omega
  · exact fun h => (parity_criterion all_components_dense).mpr (h.subset (fun _ e => e.2))

theorem no_other_iff_one_summable :
    (∀ x, ¬ OtherBasin x) ↔ Summable (reciprocal (EvenStart 1)) :=
  (no_other_iff_rank_one all_components_dense).trans (harmonicFinite_iff _)

theorem no_other_iff_exceptional_sparse :
    (∀ x, ¬ OtherBasin x) ↔ UniformlySparse Exceptional :=
  no_other_iff_sparse three_block_density

theorem exceptional_frequency :
    UniformlySparse Exceptional ∨ LowerDensity Exceptional :=
  rank_frequency_alternative three_block_density

theorem switch_frequency {S : ℕ → Prop} (hs : Invariant S) {x y : ℕ}
    (hx : 0<x) (hy : 0<y) (h₁ : S x) (h₂ : ¬ S y) :
    UniformlySparse (Changes S) ∧ ¬ Summable (reciprocal (Changes S)) :=
  ⟨sparse_switches hs,harmonic_cut hs hx hy h₁ h₂⟩

/-- Exact dichotomy for every real logarithmic exponent. -/
theorem parity_rate (s : ℝ) : LogRate ParityTest s ↔ s≤1/2 ∨ Conjecture :=
  logRate_criterion all_components_dense s

theorem conjecture_iff_power_saving {s : ℝ} (hs : 1/2<s) :
    Conjecture ↔ LogRate ParityTest s := by
  rw [parity_rate,or_iff_right (not_le_of_gt hs)]

theorem cut_critical_exponent {S : ℕ → Prop} (hs : Invariant S) {x y : ℕ}
    (hx : 0<x) (hy : 0<y) (h₁ : S x) (h₂ : ¬ S y) (s : ℝ) :
    LogRate (Changes S) s ↔ s≤1/2 := by
  constructor
  · intro h
    by_contra! hh
    obtain ⟨_,hp,he⟩ := h.saving hh
    exact switch_rate all_components_dense hs hx hy h₁ h₂ hp he
  · intro h
    obtain ⟨C,hC⟩ := switches_bound
    exact (half_rate ⟨C,hC S hs⟩).mono h


/-- Even with arbitrarily long waiting times, simultaneous agreement of
the individual labels has a sharp logarithmic obstruction. -/
theorem clock_rate (s : ℝ) : LogRate EvenNever s ↔ s≤1/2 := by
  constructor
  · intro h
    by_contra! hh
    obtain ⟨_,hp,he⟩ := h.saving hh
    exact even_clock_obstruction (component_positive (by decide)) hp he
  · intro hs
    obtain ⟨C,hC⟩ := never_upper
    have hu : ∃ C : ℕ, ∀ H : ℕ, 0<H → CountBound EvenNever H C (2^(H*H)) :=
      ⟨C,fun H hH => (hC H hH).mono (fun _ h => h.2.2)⟩
    exact (half_rate hu).mono hs

theorem clock_deadline {s : ℝ} (hs : 1/2<s) (deadline : ℕ → ℕ) :
    ¬ LogRate (fun n => 0<n ∧ n%2=0 ∧ Separate (deadline n) 1 n) s := by
  intro h
  obtain ⟨_,hp,he⟩ := h.saving hs
  exact even_deadline_obstruction (component_positive (by decide)) hp deadline he

/-- The unordered edges identify all three phases of the known cycle. -/
theorem edge_exponent (s : ℝ) : LogRate EdgeMiss s ↔ s≤1/2 ∨ Conjecture := by
  constructor
  · intro h
    by_cases hs : s≤1/2
    · exact .inl hs
    obtain ⟨_,hp,he⟩ := h.saving (lt_of_not_ge hs)
    exact .inr ((edge_rate all_components_dense hp).mpr he)
  · rintro (hs|h)
    · exact (half_rate edge_upper).mono hs
    · exact logRate_empty (edge_empty h) _

theorem conjecture_iff_harmonic_edges :
    Conjecture ↔ Summable (reciprocal EdgeMiss) :=
  (edge_harmonic all_components_dense).trans (harmonicFinite_iff _)

theorem conjecture_iff_finite_count {p : ℕ} (hp : 4≤p) :
    Conjecture ↔ ∃ C M : ℕ, ∀ u : ℕ, M≤u → ∀ X, 2^(u^(2*p))≤X →
      ∃ t, u^(p+4)*finiteMiss t X≤C*X :=
  finite_edge_criterion all_components_dense hp


/-- Critical weighted series on positive even starts. -/
theorem conjecture_iff_weighted_edges :
    Conjecture ↔ Summable (weightedReciprocal EdgeMiss) := by
  constructor
  · intro h
    rw [show weightedReciprocal EdgeMiss=(fun _ => 0) by
      funext n; simp [weightedReciprocal,reciprocal,edge_empty h]]
    exact summable_zero
  · exact fun h => (weighted_edges all_components_dense).mpr (weightedFinite_of_summable h)

theorem conjecture_iff_weighted_parity :
    Conjecture ↔ Summable (weightedReciprocal ParityTest) := by
  constructor
  · intro h
    rw [show weightedReciprocal ParityTest=(fun _ => 0) by
      funext n; simp [weightedReciprocal,reciprocal,parity_empty h]]
    exact summable_zero
  · exact fun h => (weighted_parity all_components_dense).mpr (weightedFinite_of_summable h)

theorem proper_cut_diverges {S : ℕ → Prop} (hs : Invariant S)
    {x y : ℕ} (hx : 0<x) (hy : 0<y) (h₁ : S x) (h₂ : ¬ S y) :
    ¬ Summable (weightedReciprocal (Changes S)) :=
  fun h => proper_cut_weighted all_components_dense hs hx hy h₁ h₂
    (weightedFinite_of_summable h)

theorem conjecture_iff_iterated_edges {s : ℝ} (hs : 3/2<s) :
    Conjecture ↔ IteratedRate EdgeMiss s := by
  constructor
  · intro h
    refine ⟨0,0,fun X _ => ?_⟩
    simp [tally_zero (P := EdgeMiss) (s := 0) (n := X) (fun _ _ => edge_empty h _)]
  · exact fun h => (weighted_edges all_components_dense).mpr (h.weighted hs)

theorem conjecture_iff_iterated_parity {s : ℝ} (hs : 3/2<s) :
    Conjecture ↔ IteratedRate ParityTest s := by
  constructor
  · intro h
    refine ⟨0,0,fun X _ => ?_⟩
    simp [tally_zero (P := ParityTest) (s := 0) (n := X) (fun _ _ => parity_empty h _)]
  · exact fun h => (weighted_parity all_components_dense).mpr (h.weighted hs)

theorem conjecture_iff_double_edges {q : ℝ} (hq : 1<q) :
    Conjecture ↔ DoubleRate EdgeMiss q := by
  constructor
  · intro h
    refine ⟨0,0,fun X _ => ?_⟩
    simp [tally_zero (P := EdgeMiss) (s := 0) (n := X) (fun _ _ => edge_empty h _)]
  · exact fun h => (weighted_edges all_components_dense).mpr (h.weighted hq)

theorem iterated_deadline {s : ℝ} (hs : 3/2<s) (deadline : ℕ → ℕ)
    (h : IteratedRate (fun n => LateFace (deadline n) n) s) : Conjecture :=
  weighted_deadline all_components_dense deadline (h.weighted hs)


/-- The finite test allows the same fixed width at every label.
The only deadline used is twice the bit length of the left endpoint. -/
theorem three_outcomes_summable (w : ℕ) : Summable (reciprocal (Wide w)) :=
  (harmonicFinite_iff _).mp (wide_harmonic w)

theorem three_phases_summable (d e : ℕ) : Summable (reciprocal (ThreeClocks d e)) :=
  (harmonicFinite_iff _).mp (three_clocks_harmonic d e)

theorem three_components_summable (d e : ℕ) : Summable (reciprocal (ThreeComponents d e)) :=
  (harmonicFinite_iff _).mp (three_components_harmonic d e)

theorem fast_excursion_empty (hc : Conjecture) (w n : ℕ) : ¬ FastExcursion w n := by
  rintro ⟨hn,_,he,_⟩
  exact he (((linked_one_iff hn).mpr (hc _ hn)).trans
    ((linked_one_iff (by omega : 0<n+1)).mpr (hc _ (by omega))).symm)

theorem conjecture_iff_excursions {w : ℕ} (hw : 2≤w) :
    Conjecture ↔ Summable (weightedReciprocal (FastExcursion w)) := by
  constructor
  · intro hc
    rw [show weightedReciprocal (FastExcursion w)=(fun _ => 0) by
      funext n; simp [weightedReciprocal,reciprocal,fast_excursion_empty hc]]
    exact summable_zero
  · exact fun h => (fast_excursion_criterion all_components_dense hw).mpr
      (weightedFinite_of_summable h)

theorem conjecture_iff_iterated_excursions {w : ℕ} (hw : 2≤w) {s : ℝ} (hs : 3/2<s) :
    Conjecture ↔ IteratedRate (FastExcursion w) s := by
  constructor
  · intro h
    refine ⟨0,0,fun X _ => ?_⟩
    simp [tally_zero (P := FastExcursion w) (s := 0) (n := X)
      (fun _ _ => fast_excursion_empty h _ _)]
  · exact fun h => (fast_excursion_criterion all_components_dense hw).mpr (h.weighted hs)

end Collatz
