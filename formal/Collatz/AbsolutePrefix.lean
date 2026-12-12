import Collatz.MeanApplication
import Collatz.DigitTransfer
import Collatz.PassageRows
import Collatz.PassagePower
import Collatz.Reduction

/-!
# A fixed prefix fraction for all positive densities of failures

On complete periods of a ternary progression the digit estimate gives
an additive error tending to zero. Its scale is fixed before the density
is specified. Zero is omitted from the average, so the residue zero can
be shifted to the positive representative without any loss.
-/

namespace Collatz

open Finset Passage
open scoped Classical

namespace AbsolutePrefix

private theorem flag_iterate (t n : ℕ) :
    Mean.flag Fails (shortcut^[t] n) = Mean.flag Fails n := by
  have hp : 0 < shortcut^[t] n ↔ 0 < n := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      by_cases h : 0 < n
      · exact iff_of_true (shortcut_pos (ih.mpr h)) h
      have hz : shortcut^[t] n = 0 := by omega
      simp [hz, shortcut, h]
  simp only [Mean.flag, hp, fails_shortcut_iterate]

private theorem count_bound (k u : ℕ) : oddInputs k u ≤ k := by
  induction k generalizing u with
  | zero => exact le_rfl
  | succ k ih =>
    rw [oddInputs]
    have := ih (shortcut u)
    omega

private theorem period_sample {k t m r u L : ℕ}
    (hu : u = r ∨ (u = 0 ∧ r = 2^k)) (hL : 2^t*m ≤ L) :
    Digit.sample t (oddInputs k u) m (shortcut^[k] u) (Mean.flag Fails) ≤
      ((prefixFailures k r L).card : ℝ) / ((2^t*m : ℕ) : ℝ) := by
  unfold Digit.sample
  simp only [← shortcut_lift, flag_iterate, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simp only [Mean.flag, sum_boole]
  apply Nat.cast_le.mpr
  rcases hu with h | ⟨hu, hr⟩
  · subst u
    apply card_le_card
    intro i hi
    obtain ⟨hi, _, hf⟩ := mem_filter.mp hi
    exact (mem_prefixFailures_iff_start k r L i).mpr
      ⟨lt_of_lt_of_le (mem_range.mp hi) hL, hf⟩
  · subst u
    subst r
    simp only [zero_add]
    apply card_le_card_of_injOn (fun i => i - 1)
    · intro i hi
      obtain ⟨hi, hp, hf⟩ := mem_filter.mp hi
      have hi' := lt_of_lt_of_le (mem_range.mp hi) hL
      have hz : 0 < i := Nat.pos_of_mul_pos_left hp
      apply (mem_prefixFailures_iff_start k _ L _).mpr
      dsimp only
      refine ⟨by omega, ?_⟩
      rwa [add_comm, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hz]
    · intro i hi j hj he
      have hi' : 0 < i := Nat.pos_of_mul_pos_left (mem_filter.mp hi).2.1
      have hj' : 0 < j := Nat.pos_of_mul_pos_left (mem_filter.mp hj).2.1
      dsimp only at he
      omega

private theorem avg_failures {d M N : ℕ}
    (hd : 0 < d) (hden : ∀ X ≥ M, X ≤ d * count Fails X)
    (hM : M ≤ N) (hN : 2*d ≤ N) :
    1 / (2 * (d : ℝ)) ≤ avg N (Mean.flag Fails) := by
  have hp : (0 : ℝ) < d := by exact_mod_cast hd
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have h₁ : 1 / (d : ℝ) ≤ (count Fails N : ℝ) / N := by
    rw [div_le_div_iff₀ hp hn, one_mul, mul_comm]
    exact_mod_cast hden N hM
  have h₂ : Mean.flag Fails N / N ≤ 1 / (2 * (d : ℝ)) := by
    apply (div_le_div_of_nonneg_right (Mean.flag_bound Fails N).2 hn.le).trans
    exact div_le_div_of_nonneg_left (by norm_num)
        (by positivity) (by exact_mod_cast hN)
  rw [Mean.count_eq_avg] at h₁
  rw [show 1 / (d : ℝ) = 2 * (1 / (2 * (d : ℝ))) by field_simp] at h₁
  linarith

private theorem error_small (d : ℕ) (hd : 0 < d) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ g ≤ k,
      (∑ j ∈ range g, Digit.total (100^20*k) j) ≤ 1 / (4 * (d : ℝ)) := by
  obtain ⟨C, _, k₀, he⟩ := power_error 1
  obtain ⟨M, hM⟩ := exists_nat_gt (C * (4 * (d : ℝ)))
  refine ⟨k₀ + M + 1, ?_⟩
  intro k hk g hg
  have hp : (0 : ℝ) < d := by exact_mod_cast hd
  have hq : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  calc
    _ ≤ ∑ j ∈ range k, Digit.total (100^20*k) j :=
      sum_le_sum_of_subset_of_nonneg (range_mono hg) (fun j _ _ => Digit.total_nonneg _ j)
    _ ≤ C / (k : ℝ) := by
      have h := he k (by omega)
      rw [pow_one] at h
      apply le_trans _ h
      apply le_trans _ (le_add_of_nonneg_right (by positivity))
      exact le_add_of_nonneg_left (by positivity)
    _ ≤ _ := by
      rw [div_le_div_iff₀ hq (by positivity), one_mul]
      exact hM.le.trans (Nat.cast_le.mpr (by omega))

private theorem prefix_lower {d M k L : ℕ}
    (hd : 0 < d) (hden : ∀ X ≥ M, X ≤ d * count Fails X)
    (hM : M ≤ k) (hk : 2*d ≤ k)
    (herr : ∀ g ≤ k,
      (∑ j ∈ range g, Digit.total (100^20*k) j) ≤ 1 / (4 * (d : ℝ)))
    (hL : 2^(100^20*k) ≤ L) (r : ℕ) (hr : r ≤ 2^k) :
    L ≤ 8 * d * (prefixFailures k r L).card := by
  let t := 100^20*k
  let m := L / 2^t
  let Q := 2^t*m
  have ht : k ≤ t := Nat.le_mul_of_pos_left _ (by positivity)
  have hm : 0 < m := Nat.div_pos hL (by positivity)
  have hQ : k ≤ Q := ht.trans (Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ hm))
  have hQL : Q ≤ L := Nat.mul_div_le _ _
  have hhalf : L ≤ 2 * Q := by
    have ha : L < 2^t * (m+1) := Nat.lt_mul_div_succ L (by positivity)
    rw [Nat.mul_succ] at ha
    have : 2^t ≤ Q := Nat.le_mul_of_pos_right _ hm
    unfold Q at *
    omega
  let u := if r < 2^k then r else 0
  have hu : u < 2^k ∧ (u = r ∨ (u = 0 ∧ r = 2^k)) := by
    unfold u
    split
    · exact ⟨by assumption, Or.inl rfl⟩
    · exact ⟨Nat.two_pow_pos _, Or.inr ⟨rfl, by omega⟩⟩
  let g := oddInputs k u
  have hN : k ≤ 3^g*Q := hQ.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have h₁ := avg_failures hd hden (hM.trans hN) (hk.trans hN)
  have h₂ := Digit.sample_transfer t g m (shortcut^[k] u) (Mean.flag Fails)
      (Mean.flag_bound _) (entry_lt _ _ hu.1)
  simp only [flag_iterate] at h₂
  have h₃ := (abs_le.mp (h₂.trans (herr g (count_bound _ _)))).1
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  have hh : 1 / (4 * (d:ℝ)) ≤ ((prefixFailures k r L).card : ℝ) / Q := by
    refine le_trans ?_ (period_sample hu.2 hQL)
    rw [show 1 / (2 * (d:ℝ)) = 2 * (1 / (4 * (d:ℝ))) by field_simp; norm_num] at h₁
    change 1 / (4 * (d:ℝ)) ≤ Digit.sample t g m _ _
    unfold Q at h₁
    linarith only [h₁, h₃]
  have hpos : (0:ℝ) < Q := Nat.cast_pos.mpr (by omega)
  rw [div_le_div_iff₀ (by positivity) hpos, one_mul, mul_comm] at hh
  have h' : Q ≤ 4 * d * (prefixFailures k r L).card := by exact_mod_cast hh
  exact hhalf.trans ((Nat.mul_le_mul_left 2 h').trans_eq (by ring))

end AbsolutePrefix

/-- Explicit sufficient condition on the prefix denominator. -/
theorem absolute_prefix_transfer_at (q : ℕ) (hq : 100^20 + 1 ≤ q) :
    ∀ d M : ℕ, 0 < d → (∀ X ≥ M, X ≤ d * count Fails X) →
      ∃ X₀ : ℕ, ∀ X ≥ X₀,
        let N := prefixLength q X
        let L := X / 2 ^ N
        ∀ r : ℕ, 1 ≤ r → r ≤ 2 ^ N → L ≤ 8 * d * (prefixFailures N r L).card := by
  intro d M hd hden
  obtain ⟨k₀, he⟩ := AbsolutePrefix.error_small d hd
  refine ⟨2 ^ ((k₀ + M + 2*d) * q), ?_⟩
  intro X hX
  have hx : X ≠ 0 := ne_of_gt (lt_of_lt_of_le (Nat.two_pow_pos _) hX)
  let N := prefixLength q X
  have hN : k₀ + M + 2*d ≤ N :=
    (Nat.le_div_iff_mul_le (by omega : 0 < q)).mpr ((Nat.le_log2 hx).mpr hX)
  have hL : 2^(100^20*N) ≤ X / 2^N := by
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    rw [← pow_add, ← Nat.succ_mul]
    exact (Nat.le_log2 hx).mp
      ((Nat.mul_le_mul_right N hq).trans (Nat.mul_div_le X.log2 q))
  dsimp only
  intro r _ hr
  exact AbsolutePrefix.prefix_lower hd hden (by omega) (by omega)
    (he N (by omega)) hL r hr

/-- A single denominator works for every lower-density witness, with the
starting threshold allowed to depend on that witness. -/
theorem absolute_prefix_transfer :
    ∃ q : ℕ, 2 ≤ q ∧ ∀ d M : ℕ, 0 < d → (∀ X ≥ M, X ≤ d * count Fails X) →
      ∃ X₀ : ℕ, ∀ X ≥ X₀,
        let N := prefixLength q X
        let L := X / 2 ^ N
        ∀ r : ℕ, 1 ≤ r → r ≤ 2 ^ N → L ≤ 8 * d * (prefixFailures N r L).card :=
  ⟨100^20 + 1, by decide, absolute_prefix_transfer_at _ le_rfl⟩

end Collatz
