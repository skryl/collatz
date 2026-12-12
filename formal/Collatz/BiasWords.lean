import Collatz.BiasCertificate
import Collatz.DigitParity

/-!
# A test using only counts and congruences on binary words
-/

namespace Collatz.Bias

open Finset Filter Topology Collatz.Clock Collatz.Mean
open scoped Classical

/-- A positive representative in the first X classes. The restriction
can be computed by one modular inverse since three is odd. -/
def Selected (t X p u : ℕ) : Prop :=
  ∃ y, 1 ≤ y ∧ y ≤ X ∧ 2^t ∣ 3^p * y + u

noncomputable def wordCount (t X : ℕ) (P : ℕ → Prop) : ℕ :=
  ((range (2^t)).filter fun w =>
    P (Digit.ones t w) ∧ Selected t X (Digit.ones t w) (Digit.num t w)).card

private theorem selected_iff {t X n : ℕ} (hX : X < 2^t) (hn : n < 2^t) :
    Selected t X (oddInputs t n)
      (2^t * shortcut^[t] n - 3^(oddInputs t n) * n) ↔ 1 ≤ n ∧ n ≤ X := by
  let p := oddInputs t n
  let u := 2^t * shortcut^[t] n - 3^p * n
  have hd : 2^t ∣ 3^p * n + u := by
    unfold u p
    rw [Nat.add_sub_of_le (Digit.homogeneous_le _ _)]
    exact dvd_mul_right _ _
  refine ⟨?_,fun h => ⟨n,h.1,h.2,hd⟩⟩
  rintro ⟨y,hy,hu,hv⟩
  have he : 3^p*n + u ≡ 3^p*y + u [MOD 2^t] :=
    (Nat.modEq_zero_iff_dvd.mpr hd).trans (Nat.modEq_zero_iff_dvd.mpr hv).symm
  have hc : (2^t).Coprime (3^p) := Nat.Coprime.pow_right p (Nat.Coprime.pow_left t (by decide))
  have hm := Nat.ModEq.cancel_left_of_coprime hc
    (Nat.ModEq.add_right_cancel (Nat.ModEq.refl u) he)
  rw [hm.eq_of_lt_of_lt hn (hu.trans_lt hX)]
  exact ⟨hy,hu⟩

/-- Exact count for any permitted set of Hamming weights. -/
theorem wordCount_eq {t X : ℕ} (hX : X < 2^t) (P : ℕ → Prop) :
    wordCount t X P = count (fun n => P (oddInputs t n)) X := by
  let f := fun p u => if P p ∧ Selected t X p u then (1:ℝ) else 0
  have he := (Digit.reindex t 0 0 f).symm
  simp only [pow_zero, one_mul, zero_add] at he
  have h₁ : (wordCount t X P:ℝ) = ∑ w ∈ range (2^t), f (Digit.ones t w) (Digit.num t w) := by
    simp only [wordCount,f,sum_boole]
  apply Nat.cast_injective (R := ℝ)
  rw [h₁,he]
  unfold f
  rw [sum_boole]
  congr 1
  unfold count
  apply congrArg Finset.card
  ext n
  simp only [mem_filter, mem_range, mem_anchors]
  by_cases hn : n < 2^t
  · rw [selected_iff hX hn]
    tauto
  · exact iff_of_false (fun h => hn h.1) (fun h => hn (h.2.1.trans_lt hX))

noncomputable def heavy (k : ℕ) := wordCount (9*k) (2^k-1) (fun p => 5*k < p)

theorem heavy_eq (k : ℕ) :
    heavy k = count (fun n => 5*k < oddInputs (9*k) n) (2^k-1) :=
  wordCount_eq (lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos k) (by decide : 0 < 1))
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ 9*k by omega))) _

theorem dyadic_bits {k : ℕ} (hk : 0 < k) : bits (2^k-1) = k := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hp := Nat.two_pow_pos j
  rw [bits, pow_succ]
  apply congrArg Nat.succ
  rw [Nat.log2_eq_iff (by omega),pow_succ]
  omega

theorem dyadic_top : Tendsto (fun k : ℕ => (2:ℕ)^k-1) atTop atTop :=
  tendsto_atTop_mono (f := id) (fun _ => Nat.le_sub_one_of_lt Nat.lt_two_pow_self) tendsto_id

theorem heavy_limit {h : ℝ} (hd : HasDensity Reaches h) :
    Tendsto (fun k => (heavy k:ℝ)/(↑((2:ℕ)^k-1):ℝ)) atTop (𝓝 (1-h)) := by
  apply ((nine_limit hd).comp dyadic_top).congr'
  filter_upwards [eventually_gt_atTop 0] with k hk
  simp only [Function.comp_apply, dyadic_bits hk, heavy_eq]

/-- No iteration or unbounded search for visits occurs in the finite count. -/
theorem heavy_iff :
    (∀ d K : ℕ, ∃ k ≥ K, d * heavy k < 2^k-1) ↔ Conjecture := by
  obtain ⟨h,_,_,_,hd,_⟩ := subcritical_coverage
  exact small_iff dyadic_top hd (heavy_limit hd)

end Collatz.Bias
