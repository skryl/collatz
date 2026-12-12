import Collatz.ClockRounding

/-!
# A uniform limit for monotone deadline statistics
-/

namespace Collatz.Clock

open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical

/-- A continuous nondecreasing profile with these tails passes through
every interior level. -/
structure Curve (F : ℝ → ℝ) (C : ℝ) : Prop where
  mono : Monotone F
  cont : Continuous F
  bot : Tendsto F atBot (𝓝 0)
  top : Tendsto F atTop (𝓝 C)

variable {F : ℝ → ℝ} {C a b : ℝ}

theorem Curve.level (h : Curve F C) {p : ℝ} (hp : 0 < p) (ht : p < C) :
    ∃ x, F x = p := by
  obtain ⟨x,hx⟩ := (h.bot.eventually_lt_const hp).exists
  obtain ⟨y,hy⟩ := (h.top.eventually_const_lt ht).exists
  exact intermediate_value_univ x y h.cont ⟨hx.le,hy.le⟩

theorem Curve.mem (h : Curve F C) (x : ℝ) : F x ∈ Set.Icc 0 C :=
  ⟨le_of_tendsto h.bot ((eventually_le_atBot x).mono fun _ he => h.mono he),
   ge_of_tendsto h.top ((eventually_ge_atTop x).mono fun _ he => h.mono he)⟩

theorem Curve.scale (h : Curve F C) {c : ℝ} (hc : 0 ≤ c) :
    Curve (fun x => c * F x) (c*C) :=
  ⟨fun _ _ hl => mul_le_mul_of_nonneg_left (h.mono hl) hc,
    continuous_const.mul h.cont, by simpa using h.bot.const_mul c, h.top.const_mul c⟩

theorem Curve.square (h : Curve F C) : Curve (fun x => F x ^ 2) (C^2) :=
  ⟨fun x _ hl => pow_le_pow_left₀ (h.mem x).1 (h.mono hl) 2, h.cont.pow 2,
    by simpa using h.bot.pow 2, h.top.pow 2⟩

theorem gaussian_curve (ha : amplitude a b ≠ 0) : Curve (gaussian a b) 1 := by
  let v := (variance a b).toNNReal
  have hv : v ≠ 0 := (Real.toNNReal_pos.mpr (variance_pos ha)).ne'
  let μ := gaussianReal 0 v
  have : NullSingletonClass μ := nullSingletonClass_gaussianReal hv
  have he : gaussian a b = (cdf μ : ℝ → ℝ) := by
    ext x
    rw [cdf_eq_real]
    rfl
  rw [he]
  refine ⟨monotone_cdf μ, continuous_iff_continuousAt.mpr fun x => ?_,
    tendsto_cdf_atBot μ, tendsto_cdf_atTop μ⟩
  rw [(monotone_cdf μ).continuousAt_iff_leftLim_eq_rightLim, (cdf μ).rightLim_eq]
  have hh := (cdf μ).measure_singleton x
  rw [measure_cdf, measure_singleton, eq_comm, ENNReal.ofReal_eq_zero, sub_nonpos] at hh
  exact le_antisymm ((monotone_cdf μ).leftLim_le le_rfl) hh

noncomputable def displacement (a b : ℝ) (N k : ℕ) : ℝ :=
  ((k:ℝ) - rate a b * bits N) / Real.sqrt (bits N)

theorem round_left {N k : ℕ} {t : ℝ} (h : t ≤ displacement a b N k) :
    rounded a b t N ≤ k := by
  have hs := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (bits_pos N) : (0:ℝ) < bits N)
  apply Nat.floor_le_of_le
  rw [displacement, le_div_iff₀ hs] at h
  linarith only [h]

theorem round_right {N k : ℕ} {t : ℝ} (h : displacement a b N k ≤ t) :
    k ≤ rounded a b t N := by
  have hs := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (bits_pos N) : (0:ℝ) < bits N)
  apply Nat.le_floor
  rw [displacement, div_le_iff₀ hs] at h
  linarith only [h]

variable {A : ℕ → ℕ → ℝ} {M : ℕ → ℝ}

private theorem Curve.near (h : Curve F C) (ha : ∀ N, Monotone (A N))
    (h₀ : ∀ N k, 0 ≤ A N k) (hu : ∀ N k, A N k ≤ M N)
    (ht : Tendsto M atTop (𝓝 C))
    (hl : ∀ x, Tendsto (fun N => A N (rounded a b x N)) atTop (𝓝 (F x)))
    {δ : ℝ} (hd : 0 < δ) {p : ℝ} (hp : p ∈ Set.Icc 0 C) :
    ∀ᶠ N : ℕ in atTop, ∀ k, |F (displacement a b N k) - p| < δ →
      |A N k - F (displacement a b N k)| < 3*δ := by
  have low : ∀ᶠ N : ℕ in atTop, ∀ k, p-δ < F (displacement a b N k) →
      p-2*δ < A N k := by
    by_cases hpos : 0 < p-δ
    · obtain ⟨s,hs⟩ := h.level hpos (by linarith only [hp.2, hd])
      filter_upwards [(hl s).eventually_const_lt (show p-2*δ < F s by
        linarith only [hs, hd])] with N hn
      intro k hk
      have hk' : s < displacement a b N k := h.mono.reflect_lt (hs ▸ hk)
      exact hn.trans_le (ha N (round_left hk'.le))
    · filter_upwards with N k _
      linarith only [h₀ N k,hd,not_lt.mp hpos]
  have high : ∀ᶠ N : ℕ in atTop, ∀ k, F (displacement a b N k) < p+δ →
      A N k < p+2*δ := by
    by_cases hlt : p+δ < C
    · obtain ⟨s,hs⟩ := h.level (by linarith only [hp.1, hd]) hlt
      filter_upwards [(hl s).eventually_lt_const (show F s < p+2*δ by
        linarith only [hs, hd])] with N hn
      intro k hk
      have hk' : displacement a b N k < s := h.mono.reflect_lt (hs ▸ hk)
      exact (ha N (round_right hk'.le)).trans_lt hn
    · filter_upwards [ht.eventually_lt_const (show C < p+2*δ by
        linarith only [not_lt.mp hlt, hd])] with N hn
      exact fun k _ => (hu N k).trans_lt hn
  filter_upwards [low, high] with N hn hm
  intro k hk
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hk
  have hl' := hn k (by linarith only [h₁])
  have hu' := hm k (by linarith only [h₂])
  rw [abs_lt]
  constructor <;> linarith only [h₁,h₂,hl',hu']

/-- A finite cover of the range gives a common threshold for all deadlines.
The empirical upper bound may depend on N and need only converge to C. -/
theorem Curve.uniform (h : Curve F C) (ha : ∀ N, Monotone (A N))
    (h₀ : ∀ N k, 0 ≤ A N k) (hu : ∀ N k, A N k ≤ M N)
    (ht : Tendsto M atTop (𝓝 C))
    (hl : ∀ x, Tendsto (fun N => A N (rounded a b x N)) atTop (𝓝 (F x)))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ k, |A N k - F (displacement a b N k)| < ε := by
  have hd : 0 < ε/3 := by positivity
  obtain ⟨S,hs,hS⟩ := (isCompact_Icc (a := 0) (b := C)).elim_nhds_subcover
    (fun x => Metric.ball x (ε/3)) fun x _ => Metric.ball_mem_nhds x hd
  have hb : ∀ᶠ N : ℕ in atTop, ∀ x ∈ S, ∀ k, |F (displacement a b N k) - x| < ε/3 →
      |A N k - F (displacement a b N k)| < 3*(ε/3) :=
    (eventually_all_finset _).mpr fun x hx => h.near ha h₀ hu ht hl hd (hs x hx)
  filter_upwards [hb] with N hn
  intro k
  obtain ⟨x,hm⟩ := Set.mem_iUnion.mp (hS (h.mem (displacement a b N k)))
  obtain ⟨hx,hx'⟩ := Set.mem_iUnion.mp hm
  rw [Metric.mem_ball,Real.dist_eq] at hx'
  exact (hn x hx k hx').trans_eq (by ring)

end Collatz.Clock
