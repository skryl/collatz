import Collatz.PassageUniform
import Collatz.AdaptivePower
import Collatz.DescentDensity
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Fixed barriers on the ordinary clock

The constants are uniform in both the integer barrier and the sample
endpoint. Time zero is included. In particular, any barrier that tends
to infinity with the sample size gives a density-one conclusion.
-/

namespace Collatz.Passage

open Finset
open scoped Classical

noncomputable def late (B X : ℕ) : Finset ℕ :=
  (Icc 1 X).filter fun n =>
    ∀ t ≤ 256 * (X.log2 + 1), B < collatz^[t] n

theorem late_subset {B X R : ℕ} (h : 2^R ≤ B) :
    late B X ⊆ (Icc 1 X).filter (Descent.Avoids R (128*(X.log2+1))) := by
  intro n hn
  obtain ⟨hx, hs⟩ := mem_filter.mp hn
  refine mem_filter.mpr ⟨hx, fun i hi => ?_⟩
  obtain ⟨t, ht, he⟩ := Descent.ordinary_time i n
  rw [← he]
  exact h.trans_lt (hs t (by omega))

/-- A uniform bound for any test which requires avoiding the barrier. -/
theorem power_of_subset (S : ℕ → ℕ → Finset ℕ)
    (hs : ∀ {B X R : ℕ}, 2^R ≤ B →
      S B X ⊆ (Icc 1 X).filter (Descent.Avoids R (128*(X.log2+1))))
    (a : ℝ) (ha : 0 < a) (hr : (9659067/10000000:ℝ) * (2:ℝ)^a < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ B > 0, ∀ X : ℕ, (S B X).card * (B:ℝ)^a ≤ K * X := by
  let u := (2:ℝ)^a
  have hu : 0 < u := by unfold u; positivity
  obtain ⟨C,hC,h⟩ := uniform_avoidance (1/u) ((lt_div_iff₀ hu).mpr hr)
  refine ⟨C*u, by positivity, ?_⟩
  intro B hB X
  let R := B.log2
  have h₁ := (Nat.cast_le (α := ℝ) |>.mpr
    (card_le_card (hs (X := X) (Nat.log2_self_le hB.ne')))).trans (h R X)
  have h₂ : (B:ℝ)^a ≤ u^(R+1) := by
    have hb : (B:ℝ) ≤ 2^(R+1) := by
      exact_mod_cast ((Nat.log2_lt hB.ne').mp (Nat.lt_succ_self R)).le
    apply (Real.rpow_le_rpow (Nat.cast_nonneg B) hb ha.le).trans_eq
    unfold u
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
      Real.rpow_mul (by norm_num), Real.rpow_natCast]
  apply (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans_eq
  rw [div_pow, one_pow, pow_succ]
  field_simp

/-- The bound is stated after multiplication by B^a to keep it valid
even at the empty sample. -/
theorem ordinary_power (a : ℝ) (ha : 0 < a) (hr : (9659067/10000000:ℝ) * (2:ℝ)^a < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ B > 0, ∀ X : ℕ, (late B X).card * (B:ℝ)^a ≤ K * X :=
  power_of_subset late late_subset a ha hr

/-- An explicit admissible exponent for the ordinary Collatz map. -/
theorem ordinary_nine_two_hundredths :
    ∃ K : ℝ, 0 < K ∧ ∀ B > 0, ∀ X : ℕ,
      (late B X).card * (B:ℝ)^(9/200:ℝ) ≤ K * X := by
  apply ordinary_power _ (by norm_num)
  apply lt_of_pow_lt_pow_left₀ 200 (by norm_num)
  rw [mul_pow, ← Real.rpow_natCast ((2:ℝ)^(9/200:ℝ)), ← Real.rpow_mul (by norm_num)]
  norm_num

/-- A single barrier works simultaneously for all nonempty samples. -/
theorem all_endpoints (d : ℕ) :
    ∃ B₀ : ℕ, ∀ B ≥ B₀, ∀ X > 0, d * (late B X).card < X := by
  obtain ⟨K, hK, h⟩ := uniform_avoidance (97/100) (by norm_num)
  obtain ⟨R, hR⟩ := exists_pow_lt_of_lt_one
    (show 0 < 1 / ((d+1:ℝ)*K) by positivity) (show (97/100:ℝ) < 1 by norm_num)
  refine ⟨2^R, ?_⟩
  intro B hB X hX
  have hz := (Nat.cast_le (α := ℝ) |>.mpr
    (card_le_card (late_subset (X := X) hB))).trans (h R X)
  rw [lt_div_iff₀ (by positivity)] at hR
  have h₁ := mul_lt_mul_of_pos_right hR (show (0:ℝ) < X by exact_mod_cast hX)
  have h₂ := mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg (α := ℝ) d)
  have h₃ : (0:ℝ) ≤ K * X * (97/100:ℝ)^R := by positivity
  have h₄ : (d:ℝ) * (late B X).card < X := by linarith only [h₁, h₂, h₃]
  exact_mod_cast h₄

/-- Any growing integer threshold suffices for density one. -/
theorem growing (B : ℕ → ℕ) (hB : ∀ b, ∃ N, ∀ X ≥ N, b ≤ B X) (d : ℕ) :
    ∃ N, ∀ X ≥ N, d * (late (B X) X).card < X := by
  obtain ⟨b, hb⟩ := all_endpoints d
  obtain ⟨N, hn⟩ := hB b
  exact ⟨N+1, fun X hX => hb (B X) (hn X (by omega)) X (by omega)⟩

/-- Forward invariance transports a count at rank R to every larger
sample. No density or stochastic hypothesis is used here. -/
theorem forward (c : ℝ) (hc : 1 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ R ≥ 8, ∀ X ≥ 2^R, ∀ P : ℕ → Prop,
      (∀ n, P n → P (shortcut n)) → (count P X : ℝ) ≤
        K * X * c^R * ((9659067/10000000:ℝ)^R + count P (2^R) / (2:ℝ)^R) := by
  obtain ⟨K,hK,h⟩ := uniform_landing c hc
  refine ⟨K,hK,?_⟩
  intro R hR X hX P hp
  apply (le_trans _ (h R hR X hX (anchors P (2^R))))
  apply Nat.cast_le.mpr
  apply card_le_card
  intro n hn
  obtain ⟨hl,hu,he⟩ := mem_anchors.mp hn
  have hs (i : ℕ) : 0 < shortcut^[i] n ∧ P (shortcut^[i] n) := by
    induction i with
    | zero => exact ⟨hl, he⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨shortcut_pos ih.1, hp _ ih.2⟩
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hl, hu⟩, fun i _ hi =>
    mem_anchors.mpr ⟨(hs i).1, hi.1, (hs i).2⟩⟩

/-- An explicit admissible exponent from the adaptive schedule. -/
theorem ordinary_adaptive :
    ∃ K : ℝ, 0 < K ∧ ∀ B > 0, ∀ X : ℕ,
      (late B X).card * (B:ℝ)^(12511/250000:ℝ) ≤ K * X :=
  ordinary_power _ (by norm_num) Adaptive.gain

end Collatz.Passage
