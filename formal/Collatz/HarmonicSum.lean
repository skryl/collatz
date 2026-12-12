import Collatz.HarmonicBase

/-!
# Uniform harmonic tails from cancellation of prefix sums

On a single doubling interval, subtract the right endpoint term in
partial summation. The reciprocal differences that remain telescope.
Summing the resulting bounds over successive doublings gives a
uniform bound at every upper endpoint.
-/

namespace Collatz.Harmonic

open Finset Filter

private theorem partial_bound {f : ℕ → ℝ} {A B : ℕ} {H : ℝ} (ha : 0 < A)
    (hab : A ≤ B) (hp : ∀ n ∈ Icc A B, |∑ i ∈ range n, f i| ≤ H) :
    |J f A B - (∑ i ∈ range B, f i) / B| ≤ H * (2/A - 1/B) := by
  induction B, hab using Nat.le_induction with
  | base =>
    have he : (2 : ℝ)/A - 1/A = 1/A := by ring
    rw [J, Ico_self, sum_empty, zero_sub, abs_neg, abs_div,
      abs_of_nonneg (show (0:ℝ) ≤ A by positivity), he, ← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_right (hp A (by simp)) (by positivity)
  | succ b hb ih =>
    have hb' : (0 : ℝ) < b := by exact_mod_cast ha.trans_le hb
    have hδ : 0 ≤ (1:ℝ) / b - 1 / (b+1 : ℕ) :=
      sub_nonneg.mpr (one_div_le_one_div_of_le hb' (Nat.cast_le.mpr (Nat.le_succ _)))
    have he : J f A (b+1) - (∑ i ∈ range (b+1), f i) / (b+1 : ℕ) =
        J f A b - (∑ i ∈ range b, f i) / b +
        (∑ i ∈ range (b+1), f i) * (1 / (b:ℝ) - 1 / (b+1 : ℕ)) := by
      rw [J, sum_Ico_succ_top hb, J, sum_range_succ]
      ring
    rw [he]
    have hs := ih (fun n hn => hp n (mem_Icc.mpr
      ⟨(mem_Icc.mp hn).1, (mem_Icc.mp hn).2.trans (Nat.le_succ _)⟩))
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_of_nonneg hδ]
    apply (add_le_add hs (mul_le_mul_of_nonneg_right
      (hp (b+1) (mem_Icc.mpr ⟨hb.trans (Nat.le_succ _), le_rfl⟩)) hδ)).trans_eq
    ring

private theorem doubling_bound {f : ℕ → ℝ} {A B k : ℕ} {C : ℝ} (hc : 0 < C)
    (hk : 2 ≤ k) (ha : 2^k ≤ A) (hb : B ≤ 2*A)
    (hp : ∀ n ≥ A, |∑ i ∈ range n, f i| ≤ C * n / (n.log2:ℝ)^4) :
    |J f A B| ≤ 4*C/(k:ℝ)^4 := by
  by_cases hab : A ≤ B
  · have ha' : 0 < A := lt_of_lt_of_le (by positivity) ha
    have hk' : 0 < (k:ℝ) := by exact_mod_cast (by omega : 0 < k)
    let H := C * (2*A : ℝ) / (k:ℝ)^4
    have hs : ∀ n ∈ Icc A B, |∑ i ∈ range n, f i| ≤ H := by
      intro n hn
      obtain ⟨hn₀,hn₁⟩ := mem_Icc.mp hn
      have hu : (k:ℝ) ≤ n.log2 :=
        Nat.cast_le.mpr ((Nat.le_log2 (by omega : n ≠ 0)).mpr (ha.trans hn₀))
      have hv := Nat.cast_le (α:=ℝ) |>.mpr (hn₁.trans hb)
      push_cast at hv
      exact (hp n hn₀).trans
        ((div_le_div_of_nonneg_left (by positivity) (pow_pos hk' 4)
          (pow_le_pow_left₀ hk'.le hu _)).trans
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv hc.le) (by positivity)))
    have he := partial_bound ha' hab hs
    have hg := div_le_div_of_nonneg_right (hs B (mem_Icc.mpr ⟨hab, le_rfl⟩))
      (Nat.cast_nonneg (α:=ℝ) B)
    have hj := abs_sub_abs_le_abs_sub (J f A B) ((∑ i ∈ range B, f i) / B)
    rw [abs_div, abs_of_nonneg (show (0:ℝ) ≤ B by positivity)] at hj
    have hid : 4*C/(k:ℝ)^4 = H * (2/A - 1/B) + H/B := by
      have hap : 0 < (A:ℝ) := by exact_mod_cast ha'
      have hbp : 0 < (B:ℝ) := by exact_mod_cast ha'.trans_le hab
      unfold H
      field_simp
      ring
    rw [hid]
    exact sub_le_iff_le_add.mp (hj.trans he) |>.trans (add_le_add le_rfl hg)
  · rw [J, Ico_eq_empty (by omega), sum_empty, abs_zero]
    positivity

private theorem telescope {C u : ℝ} (hc : 0 < C) (hu : 2 ≤ u) :
    4*C/u^4 + 4*C/(u+1) ≤ 4*C/u := by
  have hu' : 0 < u := by linarith
  have ha : u+1 ≤ u^3 := by
    have h := mul_le_mul_of_nonneg_right hu (sq_nonneg u)
    nlinarith [sq_nonneg (u-1)]
  field_simp
  linarith only [ha]

private theorem tail_bound {f : ℕ → ℝ} {C : ℝ} (hc : 0 < C) (U B : ℕ)
    (A k : ℕ) (hk : 2 ≤ k) (ha : 2^k ≤ A) (hb : B ≤ A+U)
    (hp : ∀ n ≥ A, |∑ i ∈ range n, f i| ≤ C * n / (n.log2:ℝ)^4) :
    |J f A B| ≤ 4*C/k := by
  induction U generalizing A k with
  | zero =>
    rw [J, Ico_eq_empty (by omega), sum_empty, abs_zero]
    positivity
  | succ u ih =>
    have ht := telescope hc (show (2 : ℝ) ≤ k by exact_mod_cast hk)
    by_cases h : B ≤ 2*A
    · exact (doubling_bound hc hk ha h hp).trans
        ((le_add_of_nonneg_right (by positivity)).trans ht)
    have hA : 0 < A := lt_of_lt_of_le (by positivity) ha
    have hA' : 2^(k+1) ≤ 2*A := by rw [pow_succ, mul_comm]; omega
    have hh := ih (2*A) (k+1) (by omega) hA' (by omega)
      (fun n hn => hp n (by omega))
    rw [Nat.cast_add, Nat.cast_one] at hh
    have he : J f A B = J f A (2*A) + J f (2*A) B :=
      (sum_Ico_consecutive _ (by omega : A ≤ 2*A) (by omega : 2*A ≤ B)).symm
    rw [he]
    exact (abs_add_le _ _).trans
      ((add_le_add (doubling_bound hc hk ha le_rfl hp) hh).trans ht)

/-- A summable prefix discrepancy gives uniform smallness of all
harmonic sums beginning sufficiently far out. -/
theorem summation {g : ℕ → ℕ → ℝ}
    (hp : ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ m : ℕ,
      |∑ n ∈ range N, g m n| ≤ C * N / (N.log2:ℝ)^4)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ A : ℕ in atTop, ∀ B m : ℕ, |J (g m) A B| ≤ ε := by
  obtain ⟨C,hc,hp⟩ := hp
  obtain ⟨N₀,h₀⟩ := eventually_atTop.mp hp
  obtain ⟨k,hk⟩ := exists_nat_gt (max (4*C/ε) 2)
  have h₂ : 2 ≤ k := by
    exact_mod_cast ((le_max_right _ _).trans hk.le)
  have hk' : (0:ℝ) < k := by linarith [show (2:ℝ) ≤ k by exact_mod_cast h₂]
  have hε : 4*C/k ≤ ε := by
    rw [div_le_iff₀ hk', mul_comm ε]
    exact (div_le_iff₀ he).mp ((le_max_left _ _).trans hk.le)
  filter_upwards [eventually_ge_atTop N₀, eventually_ge_atTop (2^k)] with A hA ha
  intro B m
  exact (tail_bound hc B B A k h₂ ha (by omega) (fun n hn => h₀ n (hA.trans hn) m)).trans hε

end Collatz.Harmonic
