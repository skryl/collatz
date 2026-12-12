import Collatz.MeanFlat
import Collatz.MeanHarmonic
import Collatz.MeanMaximum
import Collatz.MeanPairs

/-!
# The natural mean of every eventually invariant label

The estimates are uniform over all functions with the same bound
and the same threshold of invariance. No regularity of a label is
needed.
-/

namespace Collatz.Mean

open Collatz.Passage Filter Topology

private theorem small_reciprocal (ε : ℝ) (he : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 1 / (N.log2:ℝ) ≤ ε ∧ 1 / (N.log2:ℝ)^4 ≤ ε := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1/ε)
  have hk' : (0:ℝ) < k := lt_trans (by positivity) hk
  refine ⟨2^k,?_⟩
  intro N hn
  have hp := (Nat.two_pow_pos k).trans_le hn
  have hl := (Nat.le_log2 hp.ne').mpr hn
  have h₁ : (1:ℝ) ≤ N.log2 := by exact_mod_cast (show 1 ≤ N.log2 from (Nat.cast_pos.mp hk').trans_le hl)
  have h₂ : (1:ℝ)/N.log2 ≤ ε := by
    rw [div_le_iff₀ (zero_lt_one.trans_le h₁), mul_comm, ← div_le_iff₀ he]
    exact hk.le.trans (Nat.cast_le.mpr hl)
  exact ⟨h₂,(div_le_div_of_nonneg_left (by norm_num) (zero_lt_one.trans_le h₁)
    (le_self_pow₀ h₁ (by decide : 4 ≠ (0:ℕ)))).trans h₂⟩

theorem triple_flat (B : ℕ) : Stable B 3 := by
  intro ε he
  obtain ⟨N₁,h₁⟩ := harmonic B
  obtain ⟨N₂,h₂⟩ := double_flat B (ε/4) (by positivity)
  obtain ⟨N₃,h₃⟩ := small_reciprocal (ε/4) (by positivity)
  refine ⟨N₁+N₂+N₃,?_⟩
  intro N hn f hf
  have ha := h₁ (2*N) (by omega) f hf
  have hb := h₂ N (by omega) f hf
  have hc := (h₃ (2*N) (by omega)).2
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at ha
  rw [abs_le] at ha hb ⊢
  constructor <;> linarith only [ha.1, ha.2, hb.1, hb.2, hc]

/-- Beyond one cutoff independent of the label, the average changes
by at most ε on the entire remaining sequence. -/
theorem tail_flat (B : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ n ≥ N, ∀ f : ℕ → ℝ, Label B f →
      |avg n f - avg N f| ≤ ε := by
  obtain ⟨N₁,h₁⟩ := harmonic B
  obtain ⟨N₂,h₂⟩ := flat B (double_flat B) (triple_flat B) (ε/2) (by positivity)
  obtain ⟨N₃,h₃⟩ := small_reciprocal (ε/2) (by positivity)
  refine ⟨N₁+N₂+N₃+2,?_⟩
  intro N hn n hm f hf
  have hN : 2 ≤ N := by omega
  let F := fun m => avg m f
  have ha (m : ℕ) (h : m ≥ 2*N) := h₁ m (by omega) f hf
  have hb (m : ℕ) (h : m ≥ N) (hu : m < 2*N) :=
    abs_le.mp (h₂ N (by omega) m h hu.le f hf)
  have hc := (h₃ N (by omega)).1
  have hd := tail_bound F hf.avg N hN ha (avg N f + ε/2)
    (fun m h hu => by unfold F; linarith only [(hb m h hu).2]) n hm
  have hbound (m : ℕ) : 1 - F m ∈ Set.Icc (0:ℝ) 1 := by
    obtain ⟨hl,hu⟩ := hf.avg m
    unfold F
    exact ⟨by linarith, by linarith⟩
  have hd' := tail_bound (fun m => 1 - F m) hbound N hN (fun m h => by
      have h' := abs_le.mp (ha m h)
      unfold F
      rw [abs_le]
      constructor <;> linarith only [h'.1, h'.2])
    (1 - avg N f + ε/2) (fun m h hu => by unfold F; linarith only [(hb m h hu).1]) n hm
  unfold F at hd hd'
  rw [abs_le]
  constructor <;> linarith only [hd, hd', hc]

theorem uniform_cauchy (B : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ m ≥ N₀, ∀ f : ℕ → ℝ, Label B f →
      |avg n f - avg m f| ≤ ε := by
  obtain ⟨N,h⟩ := tail_flat B ε he
  refine ⟨N,?_⟩
  intro n hn m hm f hf
  rcases le_total n m with hl | hl
  · rw [abs_sub_comm]
    exact h n hn m hl f hf
  exact h m hm n hl f hf

theorem Label.hasMean {B : ℕ} {f : ℕ → ℝ} (hf : Label B f) :
    ∃ l : ℝ, Tendsto (fun N => Passage.avg N f) atTop (𝓝 l) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε he
  obtain ⟨N,h⟩ := uniform_cauchy B (ε/2) (by positivity)
  exact ⟨N, fun n hn m hm => by
    rw [Real.dist_eq]
    exact (h _ hn _ hm _ hf).trans_lt (half_lt_self he)⟩

/-- The error in the limiting average is uniform over every bounded
label invariant above the same fixed threshold. -/
theorem uniform_mean (B : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ f : ℕ → ℝ, Label B f → ∀ l : ℝ,
    Tendsto (fun n => avg n f) atTop (𝓝 l) → |avg N f - l| ≤ ε := by
  obtain ⟨N₀, h⟩ := tail_flat B ε he
  refine ⟨N₀, ?_⟩
  intro N hn f hf l hl
  rw [abs_sub_comm]
  apply le_of_tendsto ((hl.sub_const (avg N f)).abs)
  filter_upwards [eventually_ge_atTop N] with n hm
  exact h N hn n hm f hf

end Collatz.Mean
