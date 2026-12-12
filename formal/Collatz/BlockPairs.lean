import Collatz.BlockLifting
import Collatz.PairTail

/-!
# Bounding the number of surviving points by pair comparisons

Removing one point from a family changes the number of terminal points
by at most its separation indicator against any surviving representative.
We repeatedly remove a point of maximum charge. The charge differences
telescope, and each deviation from a common center is charged at most twice.
-/

namespace Collatz.Block

private theorem size_insert_le_apart (S : Family) (s t : Point) (ht : t ∈ S) :
    size (insert s S) ≤ size S + apart t s := by
  by_cases he : t = s
  · subst s
    simp [ht, apart]
  · simp only [size, apart, he, ite_false]
    exact_mod_cast Finset.card_insert_le s S

/-- Restoring a point costs at most one surviving pair after any common
continuation. The comparison point may be any member of the old family. -/
theorem fair_size_insert_le (n : ℕ) (S : Family) (s t : Point) (ht : t ∈ S) :
    fair advance n size (insert s S) ≤ fair advance n size S + apartMean n t s := by
  induction n generalizing S s t with
  | zero => exact size_insert_le_apart S s t ht
  | succ n ih =>
    have hadd (b : Bool) : advance (insert s S) b = insert (next s b) (advance S b) :=
      Finset.image_insert _ _ _
    have hmem (b : Bool) : next t b ∈ advance S b := mem_advance.mpr ⟨t, ht, rfl⟩
    rw [fair_succ, fair_succ, apartMean_succ, hadd, hadd]
    linarith only [ih _ (next s false) _ (hmem false), ih _ (next s true) _ (hmem true)]

theorem fair_size_initial_bound (n : ℕ) (S : Family) :
    fair advance n size S ≤ size S := by
  induction n generalizing S with
  | zero => exact le_rfl
  | succ n ih =>
    rw [fair_succ]
    linarith only [(ih _).trans (size_advance_le S false),
      (ih _).trans (size_advance_le S true)]

/-- Cancellation of the common real center bounds the normalized offset
moment of an ordered pair by the two individual deviations. -/
theorem pair_moment_le_dev (z : ℝ) (s t : Point) (hq : t.1 ≤ s.1) :
    Pair.moment (s.1 - t.1, (s.2 : ℤ) - 3 ^ (s.1 - t.1) * t.2) ≤
      dev z s + dev z t := by
  let k := s.1 - t.1
  let a := (s.2 : ℝ) - 3 ^ s.1 * z
  let b := (t.2 : ℝ) - 3 ^ t.1 * z
  have h3 : 1 ≤ (3 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hpos : 0 < (3 : ℝ) ^ k := by positivity
  have hp : (3 : ℝ) ^ s.1 = 3 ^ k * 3 ^ t.1 := by
    rw [← pow_add, Nat.sub_add_cancel hq]
  have he : (s.2 : ℝ) - 3 ^ k * (t.2 : ℝ) = a - 3 ^ k * b := by
    unfold a b
    rw [hp]
    ring
  have hmag : |((s.2 : ℝ) - 3 ^ k * (t.2 : ℝ)) / 3 ^ k| ≤ |a| + |b| := by
    rw [he, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_of_pos hpos]
    linarith only [le_mul_of_one_le_right (abs_nonneg a) h3]
  simp only [Pair.moment, Pair.z, Int.cast_sub, Int.cast_natCast, Int.cast_mul,
    Int.cast_pow, Int.cast_ofNat]
  change Real.sqrt |((s.2 : ℝ) - 3 ^ k * (t.2 : ℝ)) / 3 ^ k| ≤
    Real.sqrt |a| + Real.sqrt |b|
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, hmag.trans ?_⟩
  rw [add_sq, Real.sq_sqrt (abs_nonneg a), Real.sq_sqrt (abs_nonneg b)]
  linarith only [show 0 ≤ Real.sqrt |a| * Real.sqrt |b| by positivity]

/-- The fair pair bound in the coordinates of a block. -/
theorem sqrt_apartMean_le {C : ℝ} (hC : 0 ≤ C) {n : ℕ}
    (htail : ∀ w : Pair.State, Real.sqrt n * fair Pair.step n Pair.alive w ≤
      C * (1 + w.1 + Pair.moment w))
    (z : ℝ) (s t : Point) (hq : t.1 ≤ s.1) :
    Real.sqrt n * apartMean n t s ≤
      C * (1 + ((s.1 : ℝ) - t.1) + (dev z s + dev z t)) := by
  have he : Pair.meanUnmerged n t.1 s.1 t.2 s.2 =
      Pair.meanUnmerged n t.1 (t.1 + (s.1 - t.1)) t.2 s.2 := by
    rw [Nat.add_sub_of_le hq]
  rw [apartMean_eq_meanUnmerged, he, Pair.meanUnmerged_eq_fair]
  apply (htail _).trans
  apply mul_le_mul_of_nonneg_left _ hC
  simp only [Nat.cast_sub hq]
  exact add_le_add le_rfl (pair_moment_le_dev z s t hq)

/-- A deterministic reduction for functionals of finite families.
A saved deviation at the designated maximum pays for the next comparison. -/
theorem charge_bound_max {C : ℝ} (hC : 0 ≤ C) {F : Family → ℝ} (z : ℝ)
    (hsing : ∀ s, F {s} ≤ 0)
    (hadd : ∀ (A : Family) (s t : Point), t ∈ A → t.1 ≤ s.1 →
      F (insert s A) ≤ F A + C * (1 + ((s.1 : ℝ) - t.1) + (dev z s + dev z t)))
    (S : Family) (s : Point) (hs : s ∈ S) (hmax : ∀ u ∈ S, u.1 ≤ s.1)
    (l : ℕ) (hl : ∀ u ∈ S, l ≤ u.1) :
    F S ≤ C * ((s.1 : ℝ) - l + size S + 2 * mass z S - dev z s) := by
  induction S using Finset.strongInductionOn generalizing s with
  | _ S ih =>
    rcases (S.erase s).eq_empty_or_nonempty with h | h
    · have he : S = {s} := by rw [← Finset.insert_erase hs, h, Finset.insert_empty]
      subst S
      have hsize : size {s} = 1 := by simp [size]
      have hm : mass z {s} = dev z s := by simp [mass]
      rw [hsize, hm]
      have hdev : 0 ≤ dev z s := Real.sqrt_nonneg _
      have hmin : (l : ℝ) ≤ s.1 := Nat.cast_le.mpr (hl s hs)
      exact (hsing s).trans (mul_nonneg hC (by linarith only [hdev, hmin]))
    · obtain ⟨t, ht, htmax⟩ := Finset.exists_max_image (S.erase s) Prod.fst h
      have ih' := ih _ (Finset.erase_ssubset hs) t ht htmax
        (fun u hu => hl u (Finset.mem_of_mem_erase hu))
      have htS := Finset.mem_of_mem_erase ht
      have hcard : size S = size (S.erase s) + 1 := by
        unfold size
        exact_mod_cast (Finset.card_erase_add_one hs).symm
      have hm : mass z S = mass z (S.erase s) + dev z s :=
        (Finset.sum_erase_add S (dev z) hs).symm
      have hi := hadd _ s t ht (hmax t htS)
      rw [Finset.insert_erase hs] at hi
      rw [hcard, hm]
      linarith only [ih', hi]

/-- Remove one maximum at a time, comparing its future image with that
of the next maximum under the same continuation. -/
theorem sqrt_fair_size_le_max {C : ℝ} (hC : 0 ≤ C) {n : ℕ}
    (htail : ∀ w : Pair.State, Real.sqrt n * fair Pair.step n Pair.alive w ≤
      C * (1 + w.1 + Pair.moment w))
    (z : ℝ) (S : Family) (s : Point) (hs : s ∈ S)
    (hmax : ∀ u ∈ S, u.1 ≤ s.1) :
    Real.sqrt n * (fair advance n size S - 1) ≤
      C * ((s.1 : ℝ) + size S + 2 * mass z S - dev z s) := by
  suffices h : Real.sqrt n * (fair advance n size S - 1) ≤
      C * ((s.1 : ℝ) - (0 : ℕ) + size S + 2 * mass z S - dev z s) by simpa using h
  refine charge_bound_max hC (F := fun A => Real.sqrt n * (fair advance n size A - 1))
    z ?_ ?_ S s hs hmax 0 (fun _ _ => Nat.zero_le _)
  · intro u
    have he : size {u} = 1 := by simp [size]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _)
      (sub_nonpos.mpr ((fair_size_initial_bound n {u}).trans_eq he))
  · intro A u v hv hq
    have hi := fair_size_insert_le n A u v hv
    have hp := sqrt_apartMean_le hC htail z u v hq
    linarith only [hp, mul_le_mul_of_nonneg_left hi (Real.sqrt_nonneg n)]

/-- A charge cap suffices for the bound, including for the empty family. -/
theorem sqrt_fair_size_le_of_tail (htail : Pair.TailBound) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → ∀ (S : Family) (L : ℕ),
      (∀ u ∈ S, u.1 ≤ L) → ∀ z : ℝ,
      Real.sqrt n * (fair advance n size S - 1) ≤
        C * ((L : ℝ) + size S + 2 * mass z S) := by
  obtain ⟨C, hC, ht⟩ := htail
  refine ⟨C, hC, ?_⟩
  intro n hn S L hL z
  rcases S.eq_empty_or_nonempty with h | h
  · subst S
    have hs := fair_size_initial_bound n ∅
    have hzero : size ∅ = 0 := by simp [size]
    have hm : mass z ∅ = 0 := by simp [mass]
    rw [hzero, hm]
    rw [hzero] at hs
    apply (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) (by linarith only [hs])).trans
    positivity
  · obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image S Prod.fst h
    apply (sqrt_fair_size_le_max hC.le (ht n hn) z S s hs hmax).trans
    apply mul_le_mul_of_nonneg_left _ hC.le
    have hu : (s.1 : ℝ) ≤ L := Nat.cast_le.mpr (hL s hs)
    linarith only [hu, show 0 ≤ dev z s by exact Real.sqrt_nonneg _]

/-- Expected excess cardinality controlled by charge, size and total
deviation from any common center. -/
theorem sqrt_fair_size_le :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → ∀ (S : Family) (L : ℕ),
      (∀ u ∈ S, u.1 ≤ L) → ∀ z : ℝ,
      Real.sqrt n * (fair advance n size S - 1) ≤
        C * ((L : ℝ) + size S + 2 * mass z S) :=
  sqrt_fair_size_le_of_tail Pair.tailBound

end Collatz.Block
