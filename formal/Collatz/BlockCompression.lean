import Collatz.Block

/-!
# The first compression of a consecutive block

Track the span D times the slope. While it is at least one it controls
the deviation from a common center. At the first loss of that control
only polynomially many points can appear. The sum of square roots of
the spans contracts over all points, including those already counted.
-/

namespace Collatz.Block
noncomputable section

private def spanAt (D t q : ℕ) : ℝ := D * (3 : ℝ) ^ q / 2 ^ t

private def errorAt (z : ℝ) (u : Point) : ℝ := u.2 - (3 : ℝ) ^ u.1 * z

private def safe (D t : ℕ) (z : ℝ) (u : Point) : Prop :=
  1 ≤ spanAt D t u.1 ∧ |errorAt z u| ≤ ((t : ℝ) + 1) * spanAt D t u.1

private def bad (D t : ℕ) (z : ℝ) (S : Family) : Family := by
  classical
  exact S.filter fun u => ¬ safe D t z u

private def load (D t : ℕ) (S : Family) : ℝ :=
  ∑ u ∈ S, Real.sqrt (spanAt D t u.1)

private def bit (u : Point) (b : Bool) : ℕ := (u.2 + 3 ^ u.1 * b.toNat) % 2

private theorem shortcut_cast (x : ℕ) :
    (shortcut x : ℝ) = ((3 : ℝ) ^ (x % 2) * x + ↑(x % 2)) / 2 := by
  have he : shortcut x * 2 = 3 ^ (x % 2) * x + x % 2 := by
    rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [shortcut, h] <;> omega
  apply (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).mpr
  exact_mod_cast he

private theorem errorAt_next (z : ℝ) (u : Point) (b : Bool) :
    errorAt (center z b) (next u b) =
      (3 ^ bit u b * errorAt z u + (bit u b : ℝ)) / 2 := by
  simp only [errorAt, center, next, bit, shortcut_cast, Nat.cast_add, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_ofNat, pow_add]
  ring

private theorem spanAt_next (D t : ℕ) (u : Point) (b : Bool) :
    spanAt D (t + 1) (next u b).1 = (3 ^ bit u b / 2) * spanAt D t u.1 := by
  simp only [spanAt, next, bit, pow_add, pow_one]
  ring

private theorem charge_next (t : ℕ) (u : Point) (b : Bool) (hu : u.1 ≤ t) :
    (next u b).1 ≤ t + 1 := by
  unfold next
  dsimp
  omega

/- A newly exceptional child lies close to its center even when
previously exceptional points have spread out. -/
private theorem small_new (D t : ℕ) (z : ℝ) (u : Point) (b : Bool)
    (hu : safe D t z u) (hv : ¬ safe D (t + 1) (center z b) (next u b)) :
    |errorAt (center z b) (next u b)| ≤ (t : ℝ) + 2 := by
  have hbit : (bit u b : ℝ) ≤ 1 := by
    exact_mod_cast (show bit u b ≤ 1 by unfold bit; omega)
  have hle : |errorAt (center z b) (next u b)| ≤
      (t + 1 : ℝ) * spanAt D (t + 1) (next u b).1 + 1 := by
    rw [errorAt_next, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), spanAt_next]
    have h := abs_add_le ((3 : ℝ) ^ bit u b * errorAt z u) (bit u b : ℝ)
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3 ^ bit u b),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ bit u b)] at h
    linarith [mul_le_mul_of_nonneg_left hu.2
      (show (0 : ℝ) ≤ 3 ^ bit u b by positivity)]
  have hlt : spanAt D (t + 1) (next u b).1 < 1 := by
    by_contra! h
    apply hv
    refine ⟨h, ?_⟩
    rw [Nat.cast_add, Nat.cast_one]
    linarith
  linarith [mul_le_mul_of_nonneg_left hlt.le (show (0 : ℝ) ≤ t + 1 by positivity)]

/- The two coordinates fit in a small rectangle after reducing the
second coordinate modulo 2t+5. Reduction is injective on each fiber. -/
private theorem card_small (t : ℕ) (z : ℝ) (S : Family)
    (h : ∀ u ∈ S, u.1 ≤ t + 1 ∧ |errorAt z u| ≤ (t : ℝ) + 2) :
    S.card ≤ (t + 2) * (2 * t + 5) := by
  let target := Finset.range (t + 2) ×ˢ Finset.range (2 * t + 5)
  suffices S.card ≤ target.card by simpa [target] using this
  apply Finset.card_le_card_of_injOn (fun u : Point => (u.1, u.2 % (2 * t + 5)))
  · intro u hu
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (h u hu).1),
      Finset.mem_range.mpr (Nat.mod_lt _ (by omega))⟩
  · intro u hu v hv he
    obtain ⟨hq, hx⟩ := Prod.mk.injEq _ _ _ _ |>.mp he
    apply Prod.ext hq
    apply Nat.ModEq.eq_of_abs_lt hx
    have hu' := abs_le.mp (h u hu).2
    have hv' := abs_le.mp (h v hv).2
    unfold errorAt at hu' hv'
    rw [hq] at hu'
    have hdist : |(v.2 : ℝ) - u.2| < (2 : ℝ) * t + 5 := by
      rw [abs_lt]
      constructor <;> linarith
    exact_mod_cast hdist

private theorem bad_step (D t : ℕ) (z : ℝ) (S : Family) (b : Bool)
    (hq : ∀ u ∈ S, u.1 ≤ t) :
    (bad D (t + 1) (center z b) (advance S b)).card ≤
      (bad D t z S).card + (t + 2) * (2 * t + 5) := by
  classical
  let children := advance S b
  let near := children.filter fun u => |errorAt (center z b) u| ≤ (t : ℝ) + 2
  have hnear : near.card ≤ (t + 2) * (2 * t + 5) := by
    apply card_small t (center z b)
    intro u hu
    obtain ⟨hu, he⟩ := Finset.mem_filter.mp hu
    obtain ⟨w, hw, rfl⟩ := mem_advance.mp hu
    exact ⟨charge_next t w b (hq w hw), he⟩
  have hsub : bad D (t + 1) (center z b) children ⊆ advance (bad D t z S) b ∪ near := by
    intro u hu
    obtain ⟨hu, hn⟩ := Finset.mem_filter.mp hu
    obtain ⟨w, hw, rfl⟩ := mem_advance.mp hu
    apply Finset.mem_union.mpr
    by_cases hs : safe D t z w
    · exact Or.inr (Finset.mem_filter.mpr ⟨hu, small_new D t z w b hs hn⟩)
    · exact Or.inl (mem_advance.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, hs⟩, rfl⟩)
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (card_advance_le _ _) hnear))

private theorem size_bound (D t : ℕ) (z : ℝ) (S : Family) :
    size S ≤ (bad D t z S).card + load D t S := by
  classical
  have hgood : ((S.filter (safe D t z)).card : ℝ) ≤ load D t S := by
    calc
      _ = ∑ _u ∈ S.filter (safe D t z), (1 : ℝ) := by simp
      _ ≤ ∑ u ∈ S.filter (safe D t z), Real.sqrt (spanAt D t u.1) := by
        apply Finset.sum_le_sum
        exact fun _ hu => Real.one_le_sqrt.mpr (Finset.mem_filter.mp hu).2.1
      _ ≤ load D t S := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => Real.sqrt_nonneg _)
  have hsplit : (S.filter (safe D t z)).card + (bad D t z S).card = S.card :=
    Finset.card_filter_add_card_filter_not _
  unfold size
  rw [← hsplit, Nat.cast_add, add_comm]
  exact add_le_add le_rfl hgood


private theorem complementary_bits (u : Point) :
    (bit u false = 0 ∧ bit u true = 1) ∨
    (bit u false = 1 ∧ bit u true = 0) := by
  simp only [bit, Bool.toNat_false, Bool.toNat_true, mul_zero, add_zero, mul_one]
  have := Pair.three_odd u.1
  omega

private theorem span_step (D t : ℕ) (u : Point) :
    (Real.sqrt (spanAt D (t + 1) (next u false).1) +
      Real.sqrt (spanAt D (t + 1) (next u true).1)) / 2 ≤
        (31 / 32) * Real.sqrt (spanAt D t u.1) := by
  have he : Real.sqrt (1 / 2) ≤ 708 / 1000 := Real.sqrt_le_iff.mpr (by norm_num)
  have ho : Real.sqrt (3 / 2) ≤ 1225 / 1000 := Real.sqrt_le_iff.mpr (by norm_num)
  rw [spanAt_next, spanAt_next, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
  rw [← add_mul, mul_div_right_comm]
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  rcases complementary_bits u with ⟨h, h'⟩ | ⟨h, h'⟩ <;>
    rw [h, h', pow_zero, pow_one] <;> linarith

private theorem load_step (D t : ℕ) (S : Family) :
    (load D (t + 1) (advance S false) + load D (t + 1) (advance S true)) / 2 ≤
      (31 / 32) * load D t S := by
  have hi (b : Bool) : load D (t + 1) (advance S b) ≤
      ∑ u ∈ S, Real.sqrt (spanAt D (t + 1) (next u b).1) :=
    Finset.sum_image_le_of_nonneg (fun _ _ => Real.sqrt_nonneg _)
  apply (div_le_div_of_nonneg_right (add_le_add (hi false) (hi true)) (by norm_num :
    (0 : ℝ) ≤ 2)).trans
  unfold load
  rw [← Finset.sum_add_distrib, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_le_sum (fun u _ => by rw [← div_eq_mul_inv]; exact span_step D t u)


/- The deterministic exception count and the contracting load are
propagated by the same finite induction. -/
private theorem fair_size (D n t : ℕ) (z : ℝ) (S : Family)
    (hq : ∀ u ∈ S, u.1 ≤ t) (hb : (bad D t z S).card ≤ 3 * (t + 1)^3) :
    fair advance n size S ≤ 3 * ((t : ℝ) + n + 1)^3 + (31 / 32)^n * load D t S := by
  induction n generalizing t z S with
  | zero =>
    simp only [fair_zero, Nat.cast_zero, add_zero, pow_zero, one_mul]
    apply (size_bound D t z S).trans
    exact add_le_add (by exact_mod_cast hb) le_rfl
  | succ n ih =>
    have h (b : Bool) : fair advance n size (advance S b) ≤
        3 * ((t + 1 : ℕ) + (n : ℝ) + 1)^3 + (31 / 32)^n * load D (t + 1) (advance S b) := by
      apply ih (t + 1) (center z b)
      · intro u hu
        obtain ⟨w, hw, rfl⟩ := mem_advance.mp hu
        exact charge_next t w b (hq w hw)
      · apply (bad_step D t z S b hq).trans
        nlinarith [Nat.zero_le t, sq_nonneg t]
    rw [fair_succ, Nat.cast_succ]
    apply (div_le_div_of_nonneg_right (add_le_add (h false) (h true)) (by norm_num :
      (0 : ℝ) ≤ 2)).trans
    push_cast
    rw [pow_succ (31 / 32 : ℝ)]
    linarith [mul_le_mul_of_nonneg_left (load_step D t S)
      (show (0 : ℝ) ≤ (31 / 32)^n by positivity)]

private theorem initial_safe (D : ℕ) (u : Point) (hu : u ∈ initial D 1) :
    safe D 0 0 u := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
  have hi' := Finset.mem_range.mp hi
  simp [safe, errorAt, spanAt]
  exact ⟨by exact_mod_cast (show 1 ≤ D by omega), by exact_mod_cast (show 1 + i ≤ D by omega)⟩

private theorem initial_load (D : ℕ) :
    load D 0 (initial D 1) ≤ D * Real.sqrt D := by
  calc
    _ ≤ ∑ i ∈ Finset.range D, Real.sqrt (spanAt D 0 (0, 1 + i).1) :=
      Finset.sum_image_le_of_nonneg (g := fun i => (0, 1 + i))
        (f := fun u : Point => Real.sqrt (spanAt D 0 u.1)) (fun _ _ => Real.sqrt_nonneg _)
    _ = _ := by simp [spanAt]

private theorem compress (D n : ℕ) :
    fair advance n size (initial D 1) ≤
      3 * ((n : ℝ) + 1)^3 + (31 / 32)^n * (D * Real.sqrt D) := by
  have hq : ∀ u ∈ initial D 1, u.1 ≤ 0 := by
    intro u hu
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hu
    exact Nat.le_refl 0
  have hb : bad D 0 0 (initial D 1) = ∅ := by
    classical
    apply Finset.eq_empty_of_forall_notMem
    intro u hu
    obtain ⟨hu, hn⟩ := Finset.mem_filter.mp hu
    exact hn (initial_safe D u hu)
  have h := fair_size D n 0 0 (initial D 1) hq (by simp [hb])
  simp only [Nat.cast_zero, zero_add] at h
  exact h.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (initial_load D) (by positivity)))

private theorem decay_bound (D k : ℕ) (hD : D ≤ 2 ^ k) :
    (31 / 32 : ℝ)^(64 * k) * (D * Real.sqrt D) ≤ 1 := by
  have hD' : (D : ℝ) ≤ 2 ^ k := by exact_mod_cast hD
  have hs : Real.sqrt D ≤ 2 ^ k := by
    apply Real.sqrt_le_iff.mpr
    have hpow : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    exact ⟨by positivity, hD'.trans (by nlinarith)⟩
  calc
    _ ≤ (31 / 32 : ℝ)^(64 * k) * (2^k * 2^k) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hD' hs (by positivity) (by positivity)) (by positivity)
    _ = ((31 / 32 : ℝ)^64 * (2 * 2))^k := by rw [mul_pow, mul_pow, pow_mul]
    _ ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)

/-- The expected number of distinct state-count pairs is polynomial
in the binary length of the block after the first 64 m² steps. -/
theorem first_compression :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 0 < m → ∀ D : ℕ, D ≤ 2 ^ (m ^ 2) →
      fair advance (64 * m ^ 2) size (initial D 1) ≤ C * (m : ℝ) ^ 6 := by
  refine ⟨3 * 65 ^ 3 + 1, by norm_num, ?_⟩
  intro m hm D hD
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  apply (compress D (64 * m ^ 2)).trans
  push_cast
  have hle : (64 : ℝ) * m ^ 2 + 1 ≤ 65 * (m : ℝ) ^ 2 := by
    linarith [one_le_pow₀ hm' (n := 2)]
  calc
    _ ≤ 3 * (65 * (m : ℝ) ^ 2) ^ 3 + 1 :=
      add_le_add (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hle _) (by norm_num)) (decay_bound D (m ^ 2) hD)
    _ ≤ _ := by linarith [one_le_pow₀ hm' (n := 6)]

end
end Collatz.Block
