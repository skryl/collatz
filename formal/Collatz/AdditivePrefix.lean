import Collatz.AdditiveRegular
import Collatz.DigitSample

/-!
# Uniform control of prefixes by the empirical mean

Stability on the images of two and three gives flatness within
each octave by the irrational grid. On earlier octaves the sum of
errors is bounded by a geometric series.
-/

namespace Collatz.Additive

open Passage Finset Filter

variable {ι : Type} {f : ι → ℕ → ℝ}

theorem Regular.stable (h : Regular f) (a b : ℕ) :
    Phase.Stable (fun g => ∃ i, f i = g) (2^a * 3^b) := by
  intro ε he
  let q := 2^a * 3^b
  have hp : (0:ℝ) < q := by positivity
  have hu : ∀ᶠ N : ℕ in atTop, ∀ r ∈ range q, ∀ i : ι,
      (∑ n ∈ range N, |f i (q*n+r) - f i n|) ≤ ε*N :=
    (eventually_all_finset _).mpr fun r _ => eventually_atTop.mpr (h.dilate a b r ε he)
  obtain ⟨N₀,h₀⟩ := eventually_atTop.mp hu
  refine ⟨N₀+1, ?_⟩
  rintro N hN _ ⟨i,rfl⟩
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr (by omega)

  have hs : |(∑ n ∈ range (q*N), f i n) - q * ∑ n ∈ range N, f i n| ≤ q * (ε*N) := by
    rw [Digit.split_sum, ← card_range q, ← nsmul_eq_mul, ← sum_const, ← nsmul_eq_mul,
      ← sum_const, card_range, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r hr => ?_)
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simp_rw [Nat.add_comm r]
    exact h₀ _ (by omega) r hr i
  change |avg (q*N) _ - avg N _| ≤ _
  rw [avg, avg, Nat.cast_mul, ← mul_div_mul_left (∑ n ∈ range N, f i n) (N:ℝ) hp.ne',
      ← sub_div, abs_div, abs_of_pos (mul_pos hp hn), div_le_iff₀ (mul_pos hp hn)]
  exact hs.trans_eq (by ring)

theorem Regular.flat (h : Regular f) (ε : ℝ) (he : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ m ≥ n, m ≤ 2*n → ∀ i : ι,
      |avg m (f i) - avg n (f i)| ≤ ε := by
  let P := fun g => ∃ i, f i = g
  have hb : ∀ g, P g → ∀ n, g n ∈ Set.Icc (0:ℝ) 1 := by
    rintro _ ⟨i,rfl⟩
    exact h.bound i
  have h₂ : Phase.Stable P (2^1) := by simpa using h.stable 1 0
  have h₃ : Phase.Stable P (3^1) := by simpa using h.stable 0 1
  obtain ⟨N₀,h₀⟩ := Phase.grid_flat (by decide : 0 < 1) (by decide : 0 < 1) P hb h₂ h₃ ε he
  exact ⟨N₀, fun n hn m hm he' i => h₀ n hn m hm he' _ ⟨i,rfl⟩⟩

private theorem across_octaves {g : ℕ → ℝ} {M N : ℕ} {ε : ℝ} (he : 0 < ε)
    (h : ∀ n ≥ M, ∀ m ≥ n, m ≤ 2*n → |avg m g - avg n g| ≤ ε/2)
    (hm : 0 < M) (hn : M ≤ N) :
    (M:ℝ) * |avg N g - avg M g| ≤ ε*N := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases ht : N ≤ 2*M
    · refine (mul_le_mul_of_nonneg_left (h M le_rfl N hn ht) (Nat.cast_nonneg M)).trans ?_
      linarith only [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) he.le,
        mul_nonneg he.le (Nat.cast_nonneg N)]
    let K := (N+1)/2
    have h₁ : M ≤ K := by unfold K; omega
    have h₂ : K < N := by unfold K; omega
    have h₃ : M+2*K ≤ 2*N := by unfold K; omega
    have h₄ := mul_le_mul_of_nonneg_left (h K h₁ N h₂.le (by unfold K; omega))
      (Nat.cast_nonneg M)

    refine (mul_le_mul_of_nonneg_left (abs_sub_le _ (avg K g) _) (Nat.cast_nonneg M)).trans ?_
    have h₅ : (M:ℝ)+2*K ≤ 2*N := by exact_mod_cast h₃
    rw [mul_add]
    linarith only [ih K h₂ h₁, h₄, mul_le_mul_of_nonneg_left h₅ he.le]

theorem Regular.prefix (h : Regular f) (ε : ℝ) (he : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ i : ι, ∀ M ≤ N,
      |(∑ n ∈ range M, f i n) - M * avg N (f i)| ≤ ε*N := by
  obtain ⟨K,hK⟩ := h.flat (ε/2) (by positivity)
  obtain ⟨N₀,h₀⟩ := exists_nat_gt ((K+1:ℝ)/ε)
  refine ⟨N₀, fun N hN i M hM => ?_⟩
  have hs : (∑ n ∈ range M, f i n) = (M:ℝ)*avg M (f i) := by
    by_cases hz : M = 0
    · simp [hz]
    rw [avg, mul_div_cancel₀ _ (by exact_mod_cast hz)]
  rw [hs, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg M), abs_sub_comm]
  by_cases hm : K+1 ≤ M
  · exact across_octaves he (fun n hn m hmn hm' => hK n (by omega) m hmn hm' i)
      (by omega) hM
  have hl : |avg N (f i) - avg M (f i)| ≤ 1 := by
    obtain ⟨a,b⟩ := avg_bound N _ (h.bound i)
    obtain ⟨c,d⟩ := avg_bound M _ (h.bound i)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hu := (div_lt_iff₀ he).mp (h₀.trans_le (Nat.cast_le.mpr hN))
  have ht : (M:ℝ) ≤ K := Nat.cast_le.mpr (by omega)
  exact (mul_le_of_le_one_right (Nat.cast_nonneg _) hl).trans (by linarith only [hu, ht])

end Collatz.Additive
