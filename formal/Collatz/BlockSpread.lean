import Collatz.BlockPairs

/-!
# Expected charge range of a finite family

The mean count gap of an ordered pair can only increase at a visit to
level zero. The visit potential bounds this increase uniformly in time.
Removing maximal charges then controls the full range by the same
comparison as for excess cardinality.
-/

namespace Collatz.Pair

private theorem gap_cost (s : State) :
    (((step s false).1 : ℝ) + (step s true).1) / 2 ≤
      s.1 + if s.1 = 0 then 1 else 0 := by
  by_cases hk : s.1 = 0
  · by_cases hc : s.2 % 2 = 0 <;> norm_num [step, hk, hc]
  · have he : ((step s false).1 : ℝ) + (step s true).1 = 2 * s.1 := by
      suffices (step s false).1 + (step s true).1 = 2 * s.1 by exact_mod_cast this
      by_cases hc : s.2 % 2 = 0 <;> simp [step, hc, hk] <;> omega
    rw [he]
    simp only [hk, ite_false]
    linarith

/-- The expected terminal gap is at most the initial gap plus the visit
allowance, for every finite horizon. -/
theorem exists_fair_gap_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (s : State),
      fair step n (fun w => (w.1 : ℝ)) s ≤ (s.1 : ℝ) + C + moment s := by
  obtain ⟨C, V, hC, hv, hu, hd⟩ := exists_visit_potential
  let F : State → ℝ := fun w => (w.1 : ℝ) + V w
  have hF (s : State) : (F (step s false) + F (step s true)) / 2 ≤ F s + 0 := by
    by_cases hs : s = (0, 0)
    · subst s
      rw [step_zero, step_zero]
      linarith
    · unfold F
      linarith only [hd s hs, gap_cost s]
  refine ⟨C, hC, ?_⟩
  intro n s
  have hle (w : State) : (w.1 : ℝ) ≤ F w := le_add_of_nonneg_right (hv w)
  apply (fair_mono step n hle s).trans
  apply (fair_drift step n hF s).trans
  unfold F
  linarith only [hu s]

end Collatz.Pair

namespace Collatz.Block

theorem spread_nonneg (S : Family) : 0 ≤ spread S := by
  unfold spread
  split
  · rename_i h
    obtain ⟨s, hs⟩ := h
    apply sub_nonneg.mpr
    exact Nat.cast_le.mpr ((Finset.inf'_le Prod.fst hs).trans (Finset.le_sup' Prod.fst hs))
  · exact le_rfl

theorem spread_le {L : ℕ} {S : Family} (h : ∀ u ∈ S, u.1 ≤ L) :
    spread S ≤ L := by
  unfold spread
  split
  · rename_i hs
    exact (sub_le_self _ (Nat.cast_nonneg _)).trans
      (Nat.cast_le.mpr (Finset.sup'_le hs Prod.fst h))
  · exact Nat.cast_nonneg _

/-- Adding one charge increases the range by at most its distance to
any charge already present. -/
theorem spread_insert_le (S : Family) (s t : Point) (ht : t ∈ S) :
    spread (insert s S) ≤ spread S + |(t.1 : ℝ) - s.1| := by
  have hS : S.Nonempty := ⟨t, ht⟩
  have hI : (insert s S).Nonempty := ⟨s, Finset.mem_insert_self _ _⟩
  have hhi : (t.1 : ℝ) ≤ ((S.sup' hS Prod.fst : ℕ) : ℝ) :=
    Nat.cast_le.mpr (Finset.le_sup' Prod.fst ht)
  have hlo : ((S.inf' hS Prod.fst : ℕ) : ℝ) ≤ (t.1 : ℝ) :=
    Nat.cast_le.mpr (Finset.inf'_le Prod.fst ht)
  unfold spread
  rw [dite_eq_left hI, dite_eq_left hS, Finset.sup'_insert hS, Finset.inf'_insert hS,
    Nat.cast_max, Nat.cast_min, max_def, min_def]
  split <;> split <;> linarith [le_abs_self ((t.1 : ℝ) - s.1),
    neg_le_abs ((t.1 : ℝ) - s.1), abs_nonneg ((t.1 : ℝ) - s.1)]

theorem fair_spread_insert_le (n : ℕ) (S : Family) (s t : Point) (ht : t ∈ S) :
    fair advance n spread (insert s S) ≤ fair advance n spread S + gapMean n t s := by
  induction n generalizing S s t with
  | zero => exact spread_insert_le S s t ht
  | succ n ih =>
    have hadd (b : Bool) : advance (insert s S) b = insert (next s b) (advance S b) :=
      Finset.image_insert _ _ _
    have hmem (b : Bool) : next t b ∈ advance S b := mem_advance.mpr ⟨t, ht, rfl⟩
    rw [fair_succ, fair_succ, gapMean_succ, hadd, hadd]
    linarith only [ih _ (next s false) _ (hmem false), ih _ (next s true) _ (hmem true)]

@[simp] theorem fair_spread_empty (n : ℕ) : fair advance n spread ∅ = 0 := by
  induction n with
  | zero => simp [spread]
  | succ n ih => simp [fair_succ, advance, ih]

@[simp] theorem fair_spread_singleton (n : ℕ) (s : Point) :
    fair advance n spread {s} = 0 := by
  induction n generalizing s with
  | zero => simp [spread]
  | succ n ih => simp [fair_succ, advance, ih]

/-- The deterministic charge argument with its two absolute endpoints
replaced by their difference. -/
theorem charge_bound_spread {C : ℝ} (hC : 0 ≤ C) {F : Family → ℝ} (z : ℝ)
    (hempty : F ∅ ≤ 0) (hsing : ∀ s, F {s} ≤ 0)
    (hadd : ∀ (A : Family) (s t : Point), t ∈ A → t.1 ≤ s.1 →
      F (insert s A) ≤ F A + C * (1 + ((s.1 : ℝ) - t.1) + (dev z s + dev z t)))
    (S : Family) : F S ≤ C * (spread S + size S + 2 * mass z S) := by
  rcases S.eq_empty_or_nonempty with h | h
  · subst S
    simpa [size, spread, mass] using hempty
  obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image S Prod.fst h
  have he : S.sup' h Prod.fst = s.1 :=
    le_antisymm (Finset.sup'_le h Prod.fst hmax) (Finset.le_sup' Prod.fst hs)
  apply (charge_bound_max hC z hsing hadd S s hs hmax (S.inf' h Prod.fst)
    (fun _ hu => Finset.inf'_le Prod.fst hu)).trans
  apply mul_le_mul_of_nonneg_left _ hC
  unfold spread
  rw [dite_eq_left h, he]
  exact sub_le_self _ (Real.sqrt_nonneg _)

/-- The expected range has a bound uniform in the horizon n. -/
theorem fair_spread_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (S : Family) (z : ℝ),
      fair advance n spread S ≤ C * (spread S + size S + 2 * mass z S) := by
  obtain ⟨C, hC, hgap⟩ := Pair.exists_fair_gap_le
  have hpos : 0 < C + 1 := by positivity
  refine ⟨C + 1, hpos, ?_⟩
  intro n S z
  refine charge_bound_spread hpos.le (F := fair advance n spread) z
    (fair_spread_empty n).le (fun u => (fair_spread_singleton n u).le) ?_ S
  intro A u v hv hq
  apply (fair_spread_insert_le n A u v hv).trans
  apply add_le_add le_rfl
  rw [gapMean_eq_fair n v u hq]
  apply (hgap n _).trans
  simp only [Nat.cast_sub hq]
  have hq' : 0 ≤ (u.1 : ℝ) - v.1 := sub_nonneg.mpr (Nat.cast_le.mpr hq)
  have hdev : 0 ≤ dev z u + dev z v := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  linarith only [pair_moment_le_dev z u v hq, mul_nonneg hC hq', mul_nonneg hC hdev]

/-- The same range controls the expected number of extra points. -/
theorem sqrt_fair_size_le_spread :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → ∀ (S : Family) (z : ℝ),
      Real.sqrt n * (fair advance n size S - 1) ≤
        C * (spread S + size S + 2 * mass z S) := by
  obtain ⟨C, hC, htail⟩ := Pair.tailBound
  refine ⟨C, hC, ?_⟩
  intro n hn S z
  refine charge_bound_spread hC.le
    (F := fun A => Real.sqrt n * (fair advance n size A - 1)) z ?_ ?_ ?_ S
  · have hzero : size ∅ = 0 := by simp [size]
    have he := (fair_size_initial_bound n ∅).trans_eq hzero
    exact mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _)
      (sub_nonpos.mpr (he.trans zero_le_one))
  · intro u
    have he : size {u} = 1 := by simp [size]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _)
      (sub_nonpos.mpr ((fair_size_initial_bound n {u}).trans_eq he))
  · intro A u v hv hq
    have hi := fair_size_insert_le n A u v hv
    have hp := sqrt_apartMean_le hC.le (htail n hn) z u v hq
    linarith only [hp, mul_le_mul_of_nonneg_left hi (Real.sqrt_nonneg n)]

end Collatz.Block
