import Collatz.TraceImage
import Collatz.PassageRows

/-!
# Translation of joint images over one binary period

The cost of a translation counts precisely the labels shared across the cut,
even after restricting the admissible odd counts. Every shared label can
be reconstructed from a pair of indices recording a first crossing.
-/

namespace Collatz.Cut

open Finset

/-- The endpoint and odd count of a shortcut trajectory. -/
def label (k x : ℕ) : ℕ × ℕ := (shortcut^[k] x, oddInputs k x)

private def left (k r : ℕ) := (range r).image (label k)

private def right (k r : ℕ) := (Ico r (2^k)).image (label k)

/-- Distinct labels attained on both sides of the cut, within the first period. -/
def shared (k r : ℕ) := left k r ∩ right k r

theorem mem_shared {k r : ℕ} {p : ℕ × ℕ} :
    p ∈ shared k r ↔ (∃ x < r, label k x = p) ∧
      ∃ y, r ≤ y ∧ y < 2^k ∧ label k y = p := by
  simp [shared, left, right, and_assoc]

private def shift (j : ℕ) (p : ℕ × ℕ) := (p.1 + 3^p.2 * j, p.2)

private theorem shift_inj (j : ℕ) : Function.Injective (shift j) := by
  rintro ⟨x,q⟩ ⟨y,t⟩ h
  simp only [shift, Prod.mk.injEq] at h
  obtain ⟨h, rfl⟩ := h
  simp [Nat.add_right_cancel h]

private theorem label_lift (k x j : ℕ) :
    label k (x + 2^k*j) = shift j (label k x) := by
  simp only [label, shift, oddInputs_lift, shortcut_lift]

private theorem zero_image (k r : ℕ) (hr : r ≤ 2^k) :
    Trace.jointImage k 0 k = left k r ∪ right k r := by
  change (Ico 0 (0+2^k)).image (label k) = _
  unfold left right
  rw [← image_union]
  congr 1
  ext
  simp only [mem_Ico, mem_union, mem_range]
  omega

private theorem translate_image (k r : ℕ) (hr : r ≤ 2^k) :
    Trace.jointImage k r k = (left k r).image (shift 1) ∪ right k r := by
  change (Ico r (r+2^k)).image (label k) = _
  ext p
  simp only [left, right, mem_image, mem_Ico, mem_union, mem_range]
  constructor
  · rintro ⟨x, ⟨hl, hu⟩, rfl⟩
    by_cases hx : x < 2^k
    · exact Or.inr ⟨x, ⟨hl, hx⟩, rfl⟩
    · refine Or.inl ⟨_, ⟨x - 2^k, by omega, rfl⟩, ?_⟩
      rw [← label_lift, mul_one, Nat.sub_add_cancel (by omega)]
  · rintro (⟨_, ⟨x, hx, rfl⟩, rfl⟩ | ⟨x, ⟨hl, hu⟩, rfl⟩)
    · exact ⟨x + 2^k*1, by simp only [mul_one]; omega, label_lift k x 1⟩
    · exact ⟨x, by omega, rfl⟩

private theorem translate_disjoint (k r : ℕ) :
    Disjoint ((left k r).image (shift 1)) (right k r) := by
  rw [Finset.disjoint_left]
  intro p hp h
  obtain ⟨u, _, rfl⟩ := mem_image.mp hp
  obtain ⟨x, hx, he⟩ := mem_image.mp h
  have hlt := Passage.entry_lt _ _ (mem_Ico.mp hx).2
  simp only [label, shift, Prod.mk.injEq, mul_one] at he
  rw [he.1, he.2] at hlt
  omega

private theorem filter_shift (j : ℕ) (J : ℕ → Prop) [DecidablePred J] (S : Finset (ℕ × ℕ)) :
    ((S.image (shift j)).filter (fun p => J p.2)).card =
      (S.filter (fun p => J p.2)).card := by
  rw [filter_image]
  exact card_image_of_injective _ (shift_inj j)

/-- Subtracting the number of labels on the first period from the number
on the translated period gives exactly the count of shared labels. The
criterion on odd counts can be chosen separately for each period. -/
theorem translated_card (k r : ℕ) (hr : r ≤ 2^k) (J : ℕ → Prop) [DecidablePred J] :
    ((Trace.jointImage k r k).filter (fun p => J p.2)).card =
      ((Trace.jointImage k 0 k).filter (fun p => J p.2)).card +
        ((shared k r).filter (fun p => J p.2)).card := by
  rw [translate_image k r hr, zero_image k r hr, shared, filter_union, filter_union,
    filter_inter_distrib, card_union_of_disjoint ((translate_disjoint k r).mono
      (filter_subset _ _) (filter_subset _ _)), filter_shift, card_union_add_card_inter]

private theorem joint_lift (k r j : ℕ) :
    Trace.jointImage k (r + 2^k*j) k = (Trace.jointImage k r k).image (shift j) := by
  change (Ico (r + 2^k*j) (r + 2^k*j + 2^k)).image (label k) =
    ((Ico r (r + 2^k)).image (label k)).image _
  ext p
  simp only [mem_image, mem_Ico]
  constructor
  · rintro ⟨x, ⟨hl, hu⟩, rfl⟩
    refine ⟨_, ⟨x - 2^k*j, by omega, rfl⟩, ?_⟩
    rw [← label_lift, Nat.sub_add_cancel (by omega)]
  · rintro ⟨_, ⟨x, ⟨hl, hu⟩, rfl⟩, rfl⟩
    exact ⟨x + 2^k*j, by omega, label_lift k x j⟩

theorem translated_card_mod (k r : ℕ) (J : ℕ → Prop) [DecidablePred J] :
    ((Trace.jointImage k r k).filter (fun p => J p.2)).card =
      ((Trace.jointImage k 0 k).filter (fun p => J p.2)).card +
        ((shared k (r % 2^k)).filter (fun p => J p.2)).card := by
  conv => lhs; rw [← Nat.mod_add_div r (2^k), joint_lift, filter_shift]
  exact translated_card k _ (Nat.mod_lt _ (by positivity)).le J

theorem count_bound (k n : ℕ) : oddInputs k n ≤ k := by
  induction k generalizing n with
  | zero => simp [oddInputs]
  | succ k ih =>
    rw [oddInputs]
    have := ih (shortcut n)
    omega

theorem count_succ (i x : ℕ) :
    oddInputs (i+1) x = oddInputs i x + shortcut^[i] x % 2 := by
  rw [oddInputs_add_steps]
  simp [oddInputs]

theorem label_add {k i : ℕ} (hi : i ≤ k) (x : ℕ) :
    label k x = (shortcut^[k-i] (shortcut^[i] x),
      oddInputs i x + oddInputs (k-i) (shortcut^[i] x)) := by
  unfold label
  conv => lhs; rw [← Nat.sub_add_cancel hi, Function.iterate_add_apply,
    Nat.add_comm (k-i) i, oddInputs_add_steps]

/-- The first crossing of a rational cut must occur at an odd input.
Here the strict initial and weak terminal inequalities allow a point
of exact equality at the crossing. -/
theorem first_cross {k x a b : ℕ} (hx : a*x < b)
    (hk : b * 3^oddInputs k x ≤ a * 2^k * shortcut^[k] x) :
    ∃ i < k, shortcut^[i] x % 2 = 1 ∧
      b * 3^oddInputs (i+1) x ≤ a * 2^(i+1) * shortcut^[i+1] x ∧
      a * 2^(i+1) * shortcut^[i+1] x < b * 3^oddInputs (i+1) x + a * 2^i := by
  let P (i : ℕ) := b * 3^oddInputs i x ≤ a * 2^i * shortcut^[i] x
  have h : ∃ i, P i := ⟨k, hk⟩
  have hu : Nat.find h ≤ k := Nat.find_min' h hk
  have he := Nat.find_spec h
  have hl : ∀ j < Nat.find h, ¬ P j := fun _ => Nat.find_min h
  generalize Nat.find h = i at hu he hl
  cases i with
  | zero =>
    simp [P, oddInputs] at he
    omega
  | succ i =>
    have hprev := lt_of_not_ge (hl i (by omega))
    unfold P at he
    refine ⟨i, by omega, ?_⟩
    have hdouble (z : ℕ) : 2 * shortcut z = 3^(z%2) * z + z%2 := by
      unfold shortcut
      rcases Nat.mod_two_eq_zero_or_one z with hz | hz <;> simp [hz] <;> omega
    rw [count_succ, pow_add (3 : ℕ), pow_succ (2 : ℕ), Function.iterate_succ_apply',
      ← mul_assoc a, mul_assoc (a * 2^i) 2, hdouble] at he
    rcases Nat.mod_two_eq_zero_or_one (shortcut^[i] x) with heven | ho
    · simp [heven] at he
      exact (not_lt.mpr he hprev).elim
    · refine ⟨ho, ?_, ?_⟩
      · rw [count_succ, pow_add (3 : ℕ), pow_succ (2 : ℕ), Function.iterate_succ_apply',
          ← mul_assoc a, mul_assoc (a * 2^i) 2, hdouble]
        exact he
      · rw [count_succ, pow_add (3 : ℕ), pow_succ (2 : ℕ), Function.iterate_succ_apply',
          ← mul_assoc a, mul_assoc (a * 2^i) 2, hdouble, ho, pow_one]
        calc
          _ = 3 * (a * 2^i * shortcut^[i] x) + a * 2^i := by ring
          _ < 3 * (b * 3^oddInputs i x) + a * 2^i := by omega
          _ = _ := by ring

private def candidate (k r : ℕ) (e : Σ _ : ℕ, ℕ) : ℕ × ℕ :=
  let i := e.1
  let q := e.2
  let z := (r * 3^(q+1) + 2^i) / 2^(i+1)
  (shortcut^[k-(i+1)] z, q+1 + oddInputs (k-(i+1)) z)

/-- At most one shared label for each possible time and odd count at
the first crossing. -/
theorem shared_bound (k r : ℕ) : (shared k r).card ≤ k*(k+1)/2 := by
  let ranks := (range k).sigma (fun i => range (i+1))
  have h : shared k r ⊆ ranks.image (candidate k r) := by
    intro p hp
    obtain ⟨⟨x, hx, rfl⟩, y, hy, _, he⟩ := mem_shared.mp hp
    have hk : r * 3^oddInputs k x ≤ 1 * 2^k * shortcut^[k] x := by
      simp only [label, Prod.mk.injEq] at he
      rw [← he.1, ← he.2, one_mul, mul_comm]
      exact le_trans (Nat.mul_le_mul_left _ hy) (Digit.homogeneous_le _ _)
    obtain ⟨i, hi, ho, hb, hc⟩ := first_cross (x := x) (by simpa only [one_mul]) hk
    rw [count_succ, ho, one_mul] at hb
    rw [count_succ, ho, one_mul, one_mul] at hc
    have hz : (r * 3^(oddInputs i x + 1) + 2^i) / 2^(i+1) = shortcut^[i+1] x := by
      apply Nat.div_eq_of_lt_le
      · rw [mul_comm]
        omega
      · rw [mul_comm (_ + 1) (2^(_+1)), Nat.mul_add, mul_one]
        have hh : 2^(i+1) = 2^i + 2^i := by rw [pow_succ]; omega
        omega
    refine mem_image.mpr ⟨⟨i, oddInputs i x⟩,
      mem_sigma.mpr ⟨mem_range.mpr hi, mem_range.mpr (Nat.lt_succ_of_le (count_bound i x))⟩, ?_⟩
    rw [label_add hi x]
    simp only [candidate, hz, count_succ i x, ho]
  have hs : ranks.card = k*(k+1)/2 := by
    simp only [ranks, card_sigma, card_range]
    have hh := sum_range_succ' (fun i : ℕ => i) k
    rw [Finset.sum_range_id, Nat.add_sub_cancel, Nat.mul_comm (k+1) k, add_zero] at hh
    exact hh.symm
  exact (card_le_card h).trans (card_image_le.trans hs.le)

/-- Unrestricted number of distinct joint labels, at any nonnegative translation. -/
theorem joint_image_bound (k r : ℕ) :
    (Trace.jointImage k r k).card ≤ (Trace.jointImage k 0 k).card + k*(k+1)/2 := by
  have he := translated_card_mod k r (fun _ => True)
  simp only [filter_true] at he
  exact he.trans_le (Nat.add_le_add_left (shared_bound _ _) _)

end Collatz.Cut
