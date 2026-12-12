import Collatz.HarmonicBase
import Collatz.MeanLimit

/-!
# Uniform harmonic boundary for invariant observables

Writing a(n) for the prefix average of g, one has
g(n)/n = a(n+1)-a(n)+a(n+1)/n. This telescopes on a half-open
interval and leaves only a weighted sum of prefix averages.
-/

namespace Collatz.Harmonic

open Filter Finset Collatz.Passage

private theorem scaled_mean (g : ℕ → ℝ) (n : ℕ) (hn : 0 < n) :
    avg n (fun i => (1 + g i) / 2) = (1 + avg n g) / 2 := by
  unfold avg
  rw [← sum_div, sum_add_distrib]
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
  have hp : (0 : ℝ) < n := by positivity
  field_simp

private theorem flat_signed (ε : ℝ) (he : 0 < ε) :
    ∃ A₀ : ℕ, ∀ A ≥ A₀, ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
      (∀ n, g (shortcut n) = g n) → ∀ N ≥ A, |avg N g - avg A g| ≤ ε := by
  obtain ⟨A₀,hA₀⟩ := Mean.tail_flat 0 (ε/2) (by positivity)
  refine ⟨A₀ + 1, ?_⟩
  intro A hA g hg hi N hN
  have hlabel : Mean.Label 0 (fun i => (1 + g i) / 2) := by
    refine ⟨?_, fun n _ => by rw [hi]⟩
    intro n
    obtain ⟨hl,hu⟩ := abs_le.mp (hg n)
    exact ⟨by linarith, by linarith⟩
  have h := hA₀ A (by omega) N hN _ hlabel
  rw [scaled_mean _ _ (by omega), scaled_mean _ _ (by omega), abs_le] at h
  rw [abs_le]
  constructor <;> linarith only [h.1,h.2]

private theorem signed_avg_bound (g : ℕ → ℝ) (A : ℕ) (hA : 0 < A)
    (hg : ∀ n, |g n| ≤ 1) : |avg A g| ≤ 1 := by
  have hp : (0 : ℝ) < A := by positivity
  rw [avg, abs_div, abs_of_pos hp, div_le_one hp]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun n _ => hg n).trans_eq (by simp))

private theorem log_step (n : ℕ) (hn : 0 < n) :
    1 / ((n+1 : ℕ) : ℝ) ≤ Real.log ↑(n+1 : ℕ) - Real.log n ∧
      Real.log ↑(n+1 : ℕ) - Real.log n ≤ 1 / (n : ℝ) := by
  have hp : (0 : ℝ) < n := by positivity
  push_cast
  have hq : (0 : ℝ) < n + 1 := by positivity
  have h₁ := Real.log_le_sub_one_of_pos (div_pos hp hq)
  have h₂ := Real.log_le_sub_one_of_pos (div_pos hq hp)
  rw [Real.log_div hp.ne' hq.ne'] at h₁
  rw [Real.log_div hq.ne' hp.ne'] at h₂
  rw [show (n:ℝ)/(n+1)-1 = -(1/(n+1)) by field_simp; ring] at h₁
  rw [show ((n:ℝ)+1)/n-1 = 1/n by field_simp; ring] at h₂
  exact ⟨by linarith only [h₁], h₂⟩

private theorem log_interval (A B : ℕ) (ha : 0 < A) (hb : A ≤ B) :
    |(∑ n ∈ Ico A B, 1 / (n : ℝ)) - (Real.log B - Real.log A)| ≤ 1 / (A:ℝ) := by
  have h₁ : ∑ n ∈ Ico A B, (Real.log ↑(n+1 : ℕ) - Real.log n) ≤
      ∑ n ∈ Ico A B, 1 / (n : ℝ) :=
    sum_le_sum fun n h => (log_step n (ha.trans_le (mem_Ico.mp h).1)).2
  have h₂ : ∑ n ∈ Ico A B, (1 / (n : ℝ) - (Real.log ↑(n+1 : ℕ) - Real.log n)) ≤
      ∑ n ∈ Ico A B, (-(1 / ((n+1:ℕ):ℝ)) - -(1 / (n:ℝ))) := by
    refine sum_le_sum fun n h => ?_
    linarith only [(log_step n (ha.trans_le (mem_Ico.mp h).1)).1]
  rw [sum_Ico_sub (fun n => Real.log n) hb] at h₁
  rw [sum_sub_distrib, sum_Ico_sub (fun n => Real.log n) hb,
    sum_Ico_sub (fun n => -(1 / (n:ℝ))) hb] at h₂
  rw [abs_of_nonneg (sub_nonneg.mpr h₁)]
  linarith only [h₂, show (0:ℝ) ≤ 1 / B by positivity]

private theorem avg_difference (g : ℕ → ℝ) (n : ℕ) (hn : 0 < n) :
    g n / n = (avg (n+1) g - avg n g) + avg (n+1) g / n := by
  have hp : (0:ℝ) < n := by positivity
  unfold avg
  rw [sum_range_succ]
  push_cast
  field_simp
  ring

private theorem centered_sum (g : ℕ → ℝ) (A B : ℕ) (ha : 0 < A) (hb : A ≤ B) :
    J g A B - (∑ n ∈ Ico A B, 1 / (n:ℝ)) * avg A g =
      (avg B g - avg A g) + ∑ n ∈ Ico A B, (avg (n+1) g - avg A g) / n := by
  have h : J g A B = ∑ n ∈ Ico A B,
      ((avg (n+1) g - avg n g) + avg (n+1) g / n) :=
    sum_congr rfl fun n hn => avg_difference g n (ha.trans_le (mem_Ico.mp hn).1)
  rw [h, sum_add_distrib, sum_Ico_sub (fun n => avg n g) hb, sum_mul, add_sub_assoc,
    ← sum_sub_distrib]
  congr 1
  exact sum_congr rfl fun n _ => by ring

private theorem centered_bound (g : ℕ → ℝ) (A B : ℕ) (ha : 0 < A) (hb : A ≤ B)
    (hu : B ≤ 3*A) (ε : ℝ) (he : 0 < ε)
    (hf : ∀ N ≥ A, |avg N g - avg A g| ≤ ε) :
    |J g A B - (∑ n ∈ Ico A B, 1 / (n:ℝ)) * avg A g| ≤ 3 * ε := by
  rw [centered_sum g A B ha hb]
  refine (abs_add_le _ _).trans ?_
  have hp : (0 : ℝ) < A := by positivity
  have hn : ((B - A : ℕ) : ℝ) ≤ 2 * A := by
    exact_mod_cast (show B - A ≤ 2 * A by omega)
  have hs : |∑ n ∈ Ico A B, (avg (n+1) g - avg A g) / n| ≤ 2 * ε := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _n ∈ Ico A B, ε / (A:ℝ) := by
        refine sum_le_sum fun n h => ?_
        have hm := (mem_Ico.mp h).1
        rw [abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
        exact (div_le_div_of_nonneg_right (hf _ (by omega)) (Nat.cast_nonneg n)).trans
          (div_le_div_of_nonneg_left he.le hp (Nat.cast_le.mpr hm))
      _ = ((B-A:ℕ):ℝ) * (ε / A) := by simp
      _ ≤ 2 * (A:ℝ) * (ε / A) :=
        mul_le_mul_of_nonneg_right hn (by positivity)
      _ = 2 * ε := by field_simp
  linarith only [hf B hb,hs]

private theorem flat_interval (g : ℕ → ℝ) (A c : ℕ) (ha : 0 < A)
    (hc : 1 ≤ c) (hu : c ≤ 3) (ε : ℝ) (he : 0 < ε)
    (hg : ∀ n, |g n| ≤ 1) (hf : ∀ N ≥ A, |avg N g - avg A g| ≤ ε) :
    |J g A (c*A) - Real.log c * avg A g| ≤ 3*ε + 1 / A := by
  have hb : A ≤ c*A := Nat.le_mul_of_pos_left A hc
  have h₁ := centered_bound g A (c*A) ha hb (Nat.mul_le_mul_right _ hu) ε he hf
  have h₂ := log_interval A (c*A) ha hb
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity), add_sub_cancel_right] at h₂
  refine (abs_sub_le _ ((∑ n ∈ Ico A (c*A), 1 / (n:ℝ)) * avg A g) _).trans
    (add_le_add h₁ ?_)
  rw [← sub_mul,abs_mul]
  exact (mul_le_mul h₂ (signed_avg_bound g A ha hg) (abs_nonneg _) (by positivity)).trans_eq
    (mul_one _)

/-- The two harmonic boundary sums see the same prefix mean, uniformly
over all invariant observables with absolute value at most one. -/
theorem flat_boundary (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ A : ℕ in atTop, ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
      (∀ n, g (shortcut n) = g n) →
      |L g A - (Real.log 2 - Real.log 3 / 2) * Passage.avg A g| ≤ ε := by
  obtain ⟨A₀,h₀⟩ := flat_signed (ε/6) (by positivity)
  obtain ⟨M,hM⟩ := exists_nat_gt (6/ε)
  filter_upwards [eventually_ge_atTop (A₀+M+1)] with A hA
  intro g hg hi
  have ha : 0 < A := by omega
  have hp : (0:ℝ) < A := by positivity
  have hq : (1:ℝ)/A ≤ ε/6 := by
    have hm : (6:ℝ) / ε ≤ A := hM.le.trans (Nat.cast_le.mpr (by omega))
    rw [div_le_iff₀ he] at hm
    rw [div_le_iff₀ hp]
    linarith only [hm]
  have h₂ := flat_interval g A 2 ha (by decide) (by decide) (ε/6) (by positivity) hg (h₀ A (by omega) g hg hi)
  have h₃ := flat_interval g A 3 ha (by decide) (by decide) (ε/6) (by positivity) hg (h₀ A (by omega) g hg hi)
  norm_num only [Nat.cast_ofNat] at h₂ h₃
  rw [abs_le] at h₂ h₃
  rw [L, abs_le]
  constructor <;> linarith only [h₂.1,h₂.2,h₃.1,h₃.2,hq]

end Collatz.Harmonic
