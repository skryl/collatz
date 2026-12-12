import Collatz.Mean

/-!
# A maximum principle for averages with small recurrence error

At binary rank k the two children have ranks k−1 and at most k+1.
The gain from adding 1/k beats the error k⁻⁴. Subtracting εk then
forces a maximum onto a finite interval without losing this gain.
For each desired endpoint choose ε to cancel the correction there.
-/

namespace Collatz.Mean

open Finset

private theorem rank_mono {m n : ℕ} (h : m ≤ n) : (m.log2 : ℝ) ≤ n.log2 := by
  rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
  exact Nat.cast_le.mpr (Nat.log_mono_right h)

private theorem rank_one {n : ℕ} (h : 2 ≤ n) : 1 ≤ (n.log2 : ℝ) := by
  exact_mod_cast (Nat.le_log2 (by omega : n ≠ 0)).mpr (show 2^1 ≤ n from h)

private theorem reciprocal_gain {k : ℝ} (hk : 1 < k) :
    1/k + 1/k^4 < (1/(k-1) + 1/(k+1))/2 := by
  have hp : 0 < k := by linarith
  have hm := sub_pos.mpr hk
  have he : (1/(k-1) + 1/(k+1))/2 = 1/k + 1/(k*(k-1)*(k+1)) := by
    field_simp
    ring
  rw [he]
  gcongr
  nlinarith only [hp, mul_pos (show 0 < k^3 by positivity) hm]

private noncomputable def tilted (F : ℕ → ℝ) (ε : ℝ) (n : ℕ) : ℝ :=
  F n + 1 / (n.log2 : ℝ) - ε * n.log2

/-- The corrected value is strictly below the average of its two
children. The rank of the larger child need only be bounded above. -/
private theorem tilted_lt {F : ℕ → ℝ} {ε : ℝ} (he : 0 < ε) {n : ℕ} (hn : 4 ≤ n)
    (h : |F n - (F (n/2) + F (3*(n/2))) / 2| ≤ 1 / (n.log2:ℝ)^4) :
    tilted F ε n < (tilted F ε (n/2) + tilted F ε (3*(n/2))) / 2 := by
  have ha : ((n/2).log2 : ℝ) = n.log2 - 1 := by
    rw [Nat.log2_def n, ite_eq_left (by omega)]
    push_cast
    ring
  have hb : ((3*(n/2)).log2 : ℝ) ≤ n.log2 + 1 := by
    have hu := rank_mono (show 3*(n/2) ≤ 2*n by omega)
    rw [Nat.log2_two_mul (by omega), Nat.cast_add, Nat.cast_one] at hu
    exact hu
  have hk : 1 < (n.log2 : ℝ) := by linarith [rank_one (show 2 ≤ n/2 by omega)]
  have hu := one_div_le_one_div_of_le (lt_of_lt_of_le zero_lt_one
    (rank_one (show 2 ≤ 3*(n/2) by omega))) hb
  have hl := mul_le_mul_of_nonneg_left hb he.le
  unfold tilted
  rw [ha]
  linarith only [hu, hl, reciprocal_gain hk, (abs_le.mp h).2]

/-- A bounded first octave controls the entire tail whenever the
recurrence is strict and the excess is confined to a finite set. -/
private theorem maximum (G : ℕ → ℝ) (N : ℕ) (B : ℝ)
    (hb : ∀ n ≥ N, n < 2*N → G n ≤ B)
    (hs : ∀ n ≥ 2*N, G n < (G (n/2) + G (3*(n/2))) / 2)
    (hu : ∃ L, ∀ n ≥ L, G n ≤ B) : ∀ n ≥ N, G n ≤ B := by
  obtain ⟨L, hL⟩ := hu
  intro n hn
  by_contra! h
  obtain ⟨m, hm, hmax⟩ := exists_max_image (Icc N (max n L)) G
    ⟨n, mem_Icc.mpr ⟨hn, le_max_left _ _⟩⟩
  have hgt : B < G m := h.trans_le (hmax n (mem_Icc.mpr ⟨hn, le_max_left _ _⟩))
  have hm' : 2*N ≤ m :=
    le_of_not_gt fun he => hgt.not_ge (hb m (mem_Icc.mp hm).1 he)
  have hdom : ∀ i ≥ N, G i ≤ G m := by
    intro i hi
    by_cases hi' : i ≤ max n L
    · exact hmax i (mem_Icc.mpr ⟨hi, hi'⟩)
    · exact (hL i (by omega)).trans hgt.le
  linarith only [hs m hm', hdom (m/2) (by omega), hdom (3*(m/2)) (by omega)]

private theorem tail_tilted (F : ℕ → ℝ) (hF : ∀ n, F n ∈ Set.Icc (0:ℝ) 1)
    (N : ℕ) (hN : 2 ≤ N)
    (h : ∀ n ≥ 2*N, |F n - (F (n/2) + F (3*(n/2))) / 2| ≤ 1 / (n.log2:ℝ)^4)
    (M : ℝ) (hm : ∀ n ≥ N, n < 2*N → F n ≤ M) (ε : ℝ) (he : 0 < ε) :
    ∀ n ≥ N, tilted F ε n ≤ M + 1 / (N.log2:ℝ) := by
  refine maximum _ _ _ ?_ (fun n hn => tilted_lt he (by omega) (h n hn)) ?_
  · intro n hn hu
    have hi := one_div_le_one_div_of_le (lt_of_lt_of_le zero_lt_one (rank_one hN))
      (rank_mono hn)
    unfold tilted
    exact (sub_le_self _ (by positivity)).trans (add_le_add (hm n hn hu) hi)
  · have hm' : 0 ≤ M := (hF N).1.trans (hm N le_rfl (by omega))
    obtain ⟨L, hL⟩ := exists_nat_gt (2 / ε)
    refine ⟨max 2 (2^L), ?_⟩
    intro n hn
    have hk : 1 ≤ (n.log2:ℝ) := rank_one (by omega)
    have hr : (L:ℝ) ≤ n.log2 := Nat.cast_le.mpr
      ((Nat.le_log2 (by omega)).mpr (le_of_max_le_right hn))
    have hl : 2 < ε * n.log2 := by
      rw [mul_comm]
      exact (div_lt_iff₀ he).mp (hL.trans_le hr)
    have hi := one_div_le_one_div_of_le zero_lt_one hk
    rw [div_one] at hi
    unfold tilted
    apply le_trans _ (show 0 ≤ M + 1 / (N.log2:ℝ) by positivity)
    linarith only [(hF n).2, hi, hl]

/-- An upper bound on one binary octave propagates to the entire
tail, with an error bounded by the reciprocal of its initial rank.
For each endpoint n, setting ε = 1/log₂(n)² cancels the tilt there. -/
theorem tail_bound (F : ℕ → ℝ) (hF : ∀ n, F n ∈ Set.Icc (0:ℝ) 1)
    (N : ℕ) (hN : 2 ≤ N)
    (h : ∀ n ≥ 2*N, |F n - (F (n/2) + F (3*(n/2))) / 2| ≤ 1 / (n.log2:ℝ)^4)
    (M : ℝ) (hm : ∀ n ≥ N, n < 2*N → F n ≤ M) :
    ∀ n ≥ N, F n ≤ M + 1 / (N.log2:ℝ) := by
  intro n hn
  have hk : 0 < (n.log2 : ℝ) := lt_of_lt_of_le zero_lt_one (rank_one (hN.trans hn))
  have hb := tail_tilted F hF N hN h M hm (1 / (n.log2 : ℝ)^2) (by positivity) n hn
  have he : (1 / (n.log2 : ℝ)^2) * n.log2 = 1 / (n.log2 : ℝ) := by field_simp
  rwa [tilted, he, add_sub_cancel_right] at hb

end Collatz.Mean
