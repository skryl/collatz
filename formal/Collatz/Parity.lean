import Collatz.Counts

/-!
# Binary residues and simultaneous mergers

A binary word records the successive parities of the inputs to the shortcut
map. Every word of length k occurs in precisely one residue class modulo
2^k. Equal odd counts make the affine slopes equal, so a simultaneous
merger with balanced counts is an event modulo the same power of two.
-/

namespace Collatz

theorem shortcut_add_two_mul (r z : ℕ) :
    shortcut (r + 2 * z) = shortcut r + 3 ^ (r % 2) * z := by
  unfold shortcut
  rw [Nat.add_mul_mod_self_left]
  rcases Nat.mod_two_eq_zero_or_one r with h | h <;> simp [h] <;> omega

private theorem shortcut_lift_step (k r z : ℕ) :
    shortcut (r + 2 ^ (k + 1) * z) =
      shortcut r + 2 ^ k * (3 ^ (r % 2) * z) := by
  rw [pow_succ', mul_assoc, shortcut_add_two_mul, mul_left_comm (3 ^ (r % 2))]

/-- Lifting an input by a multiple of 2^k changes the endpoint by the
same multiple of 3 raised to the odd-input count. -/
theorem shortcut_lift (k r z : ℕ) :
    shortcut^[k] (r + 2 ^ k * z) = shortcut^[k] r + 3 ^ oddInputs k r * z := by
  induction k generalizing r z with
  | zero => simp [oddInputs]
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      shortcut_lift_step, ih, oddInputs, pow_add, mul_assoc]

theorem oddInputs_lift (k r z : ℕ) :
    oddInputs k (r + 2 ^ k * z) = oddInputs k r := by
  induction k generalizing r z with
  | zero => rfl
  | succ k ih =>
    rw [oddInputs, oddInputs, shortcut_lift_step, ih, pow_succ', mul_assoc,
      Nat.add_mul_mod_self_left]

/-- The i-th letter is the parity before taking step i+1. -/
def parityWord (k n : ℕ) : Fin k → Fin 2 :=
  fun i => ⟨shortcut^[i.val] n % 2, Nat.mod_lt _ (by decide)⟩

theorem parityWord_lift (k r z : ℕ) :
    parityWord k (r + 2 ^ k * z) = parityWord k r := by
  funext i
  apply Fin.ext
  change shortcut^[i.val] (r + 2 ^ k * z) % 2 = shortcut^[i.val] r % 2
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le i.isLt
  rw [congrArg (fun m : ℕ => (2 : ℕ) ^ m) hb, pow_add, pow_succ, mul_assoc, mul_assoc,
    shortcut_lift, mul_left_comm (3 ^ oddInputs i.val r),
    Nat.add_mul_mod_self_left]

/-- Recover the input residue from the word, cancelling the odd factor
3 in the branch with odd first letter. -/
theorem modEq_of_parityWord_eq {k r s : ℕ} (h : parityWord k r = parityWord k s) :
    r ≡ s [MOD 2 ^ k] := by
  induction k generalizing r s with
  | zero => simp [Nat.ModEq, Nat.mod_one]
  | succ k ih =>
    have h₀ : r % 2 = s % 2 := congrArg Fin.val (congrFun h 0)
    have ht : shortcut r ≡ shortcut s [MOD 2 ^ k] := by
      apply ih
      funext i
      exact congrFun h i.succ
    obtain ⟨a, ha⟩ : ∃ a, r = 2 * a + r % 2 := ⟨r / 2, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, s = 2 * b + r % 2 := ⟨s / 2, by omega⟩
    rw [pow_succ']
    rcases Nat.mod_two_eq_zero_or_one r with he | he
    · rw [he, add_zero] at ha hb
      rw [ha, hb, shortcut_even, shortcut_even] at ht
      rw [ha, hb]
      exact ht.mul_left' 2
    · rw [he] at ha hb
      rw [ha, hb, shortcut_odd, shortcut_odd] at ht
      have hc : (2 ^ k).Coprime 3 := Nat.Coprime.pow_left k (by decide)
      have hab : a ≡ b [MOD 2 ^ k] :=
        Nat.ModEq.cancel_left_of_coprime hc (Nat.ModEq.add_right_cancel (Nat.ModEq.refl 2) ht)
      rw [ha, hb]
      exact (hab.mul_left' 2).add_right 1

theorem parityWord_eq_iff (k r s : ℕ) :
    parityWord k r = parityWord k s ↔ r ≡ s [MOD 2 ^ k] := by
  refine ⟨modEq_of_parityWord_eq, ?_⟩
  intro h
  have hm (n : ℕ) : parityWord k n = parityWord k (n % 2 ^ k) := by
    simpa only [Nat.mod_add_div] using parityWord_lift k (n % 2 ^ k) (n / 2 ^ k)
  rw [hm r, hm s, show r % 2 ^ k = s % 2 ^ k from h]

theorem parityWord_bijective (k : ℕ) :
    Function.Bijective (fun r : Fin (2 ^ k) => parityWord k r.val) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp⟩
  intro r s h
  exact Fin.ext ((modEq_of_parityWord_eq h).eq_of_lt_of_lt r.isLt s.isLt)

/-- Equivalence between binary residue classes and complete parity histories. -/
noncomputable def parityEquiv (k : ℕ) : Fin (2 ^ k) ≃ (Fin k → Fin 2) :=
  Equiv.ofBijective _ (parityWord_bijective k)

/-- The odd-input count is exactly the number of ones in the word. -/
theorem oddInputs_eq_sum_parityWord (k n : ℕ) :
    oddInputs k n = ∑ i : Fin k, (parityWord k n i).val := by
  induction k generalizing n with
  | zero => simp [oddInputs]
  | succ k ih =>
    rw [oddInputs, ih, Fin.sum_univ_succ, Nat.add_comm]
    rfl

theorem oddInputs_add_steps (k t n : ℕ) :
    oddInputs (k + t) n = oddInputs k n + oddInputs t (shortcut^[k] n) := by
  induction k generalizing n with
  | zero => simp [oddInputs]
  | succ k ih =>
    rw [Nat.succ_add, oddInputs, ih, oddInputs, Function.iterate_succ_apply]
    omega

/-- All D consecutive starts have the same endpoint and odd-input count
after k steps. Both values are compared to those of the anchor n. -/
def BalancedMerger (k D n : ℕ) : Prop :=
  ∀ i < D, oddInputs k (n + i) = oddInputs k n ∧ shortcut^[k] (n + i) = shortcut^[k] n

theorem balancedMerger_lift_iff (k D n z : ℕ) :
    BalancedMerger k D (n + 2 ^ k * z) ↔ BalancedMerger k D n := by
  unfold BalancedMerger
  apply forall_congr'
  intro i
  apply forall_congr'
  intro _
  rw [Nat.add_right_comm n, oddInputs_lift, oddInputs_lift, shortcut_lift, shortcut_lift]
  exact and_congr_right fun h => by rw [h, Nat.add_right_cancel_iff]

theorem balancedMerger_periodic (k D : ℕ) :
    Function.Periodic (BalancedMerger k D) (2 ^ k) := by
  intro n
  apply propext
  simpa only [mul_one] using balancedMerger_lift_iff k D n 1

theorem balancedMerger_mod_iff (k D n : ℕ) :
    BalancedMerger k D n ↔ BalancedMerger k D (n % 2 ^ k) := by
  simpa only [Nat.mod_add_div] using
    balancedMerger_lift_iff k D (n % 2 ^ k) (n / 2 ^ k)

/-- A balanced merger persists at every later time. -/
theorem BalancedMerger.add_steps {k D n : ℕ} (h : BalancedMerger k D n) (t : ℕ) :
    BalancedMerger (k + t) D n := by
  intro i hi
  obtain ⟨hc, he⟩ := h i hi
  rw [oddInputs_add_steps, oddInputs_add_steps, hc, he,
    Nat.add_comm k t, Function.iterate_add_apply, Function.iterate_add_apply, he]
  exact ⟨rfl, rfl⟩

/-- Two endpoint comparisons suffice to detect a balanced merger.
The comparison one full period later recovers equality of the slopes. -/
theorem balancedMerger_iff_two_blocks (k D n : ℕ) :
    BalancedMerger k D n ↔
      (∀ i < D, shortcut^[k] (n + i) = shortcut^[k] n) ∧
      (∀ i < D, shortcut^[k] (n + 2 ^ k + i) = shortcut^[k] (n + 2 ^ k)) := by
  constructor
  · intro h
    have ht : BalancedMerger k D (n + 2 ^ k) := (balancedMerger_periodic k D n).symm ▸ h
    exact ⟨fun i hi => (h i hi).2, fun i hi => (ht i hi).2⟩
  · rintro ⟨h, ht⟩ i hi
    refine ⟨?_, h i hi⟩
    have hh := ht i hi
    rw [Nat.add_right_comm n, ← mul_one (2 ^ k), shortcut_lift, shortcut_lift,
      h i hi, mul_one, mul_one, Nat.add_left_cancel_iff] at hh
    exact (Nat.pow_right_inj (by decide : 1 < 3)).mp hh

/-- Within a merged block, failure of the anchor and failure of any
other member are equivalent. -/
theorem BalancedMerger.fails_iff {k D n i : ℕ} (h : BalancedMerger k D n) (hi : i < D) :
    Fails (n + i) ↔ Fails n := by
  rw [← fails_shortcut_iterate k (n + i), (h i hi).2, fails_shortcut_iterate]

theorem BalancedMerger.misses_iff {k D n : ℕ} (h : BalancedMerger k D n) (hD : 0 < D) :
    Misses D n ↔ Fails n := by
  exact ⟨fun hm => (h.fails_iff hD).mp (hm 0 hD),
    fun hn i hi => (h.fails_iff hi).mpr hn⟩

end Collatz
