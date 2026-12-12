import Collatz.PhaseOrdinaryEnergy
import Collatz.PhaseState

/-! # Uniform approximation of a bivariate minimum profile

Near each interior probability level, use matching quantiles of the
two clock laws. Below the level only one of the marginal upper bounds
is needed. Above the level monotonicity in both coordinates suffices.
-/

namespace Collatz.Phase

open Filter Topology Clock

theorem curve_min {c : ℝ} (hc : 0 ≤ c) {A : ℕ → ℕ → ℕ → ℝ} {M : ℕ → ℝ}
    (hm : ∀ N k l i j, k ≤ i → l ≤ j → A N k l ≤ A N i j)
    (hl : ∀ N k l, 0 ≤ A N k l) (hu : ∀ N k l, A N k l ≤ M N)
    (ht : Tendsto M atTop (𝓝 c))
    (h : ∀ t s : ℝ, Tendsto (fun N => A N (rounded 1 0 t N) (rounded 1 1 s N))
      atTop (𝓝 (c * min (gaussian 1 0 t) (gaussian 1 1 s))))
    (hk : ∀ t : ℝ, ∃ B : ℕ → ℝ, Tendsto B atTop (𝓝 (c*gaussian 1 0 t)) ∧
      ∀ N l, A N (rounded 1 0 t N) l ≤ B N)
    (hj : ∀ s : ℝ, ∃ B : ℕ → ℝ, Tendsto B atTop (𝓝 (c*gaussian 1 1 s)) ∧
      ∀ N k, A N k (rounded 1 1 s N) ≤ B N)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ k l, |A N k l - c * min (admitted N k) (ordinaryAdmitted N l)| < ε := by
  let f := fun t => c * gaussian 1 0 t
  let g := fun s => c * gaussian 1 1 s
  have hf : Curve f c := by
    simpa only [mul_one] using (gaussian_curve
      (amplitude_pos (a:=1) (b:=0) (by norm_num) (by norm_num) (by norm_num)).ne').scale hc
  have hg : Curve g c := by
    simpa only [mul_one] using (gaussian_curve
      (amplitude_pos (a:=1) (b:=1) (by norm_num) (by norm_num) (by norm_num)).ne').scale hc
  let F := fun N k l => min (f (displacement 1 0 N k)) (g (displacement 1 1 N l))
  let δ := ε/3
  have hd : 0 < δ := by unfold δ; positivity
  have low (p : ℝ) (hp : p ∈ Set.Icc 0 c) :
      ∀ᶠ N : ℕ in atTop, ∀ k l, p-δ < F N k l → p-2*δ < A N k l := by
    by_cases h₀ : 0 < p-δ
    · obtain ⟨t,hf'⟩ := hf.level h₀ (by linarith only [hp.2,hd])
      obtain ⟨s,hg'⟩ := hg.level h₀ (by linarith only [hp.2,hd])
      have hv := h t s
      rw [mul_min_of_nonneg _ _ hc] at hv
      change Tendsto _ _ (𝓝 (min (f t) (g s))) at hv
      rw [hf', hg', min_self] at hv
      filter_upwards [hv.eventually_const_lt (show p-2*δ < p-δ by linarith only [hd])]
        with N hn k l hkl
      have hx := hf.mono.reflect_lt (lt_of_eq_of_lt hf' (lt_min_iff.mp hkl).1)
      have hy := hg.mono.reflect_lt (lt_of_eq_of_lt hg' (lt_min_iff.mp hkl).2)
      exact hn.trans_le (hm N _ _ _ _ (round_left hx.le) (round_left hy.le))
    filter_upwards with N k l _
    linarith only [hl N k l,hd,not_lt.mp h₀]

  have high (p : ℝ) (hp : p ∈ Set.Icc 0 c) :
      ∀ᶠ N : ℕ in atTop, ∀ k l, F N k l < p+δ → A N k l < p+2*δ := by
    by_cases h₀ : p+δ < c
    · obtain ⟨t,hf'⟩ := hf.level (by linarith only [hp.1,hd]) h₀
      obtain ⟨s,hg'⟩ := hg.level (by linarith only [hp.1,hd]) h₀
      obtain ⟨B,hB,hB'⟩ := hk t
      obtain ⟨D,hD,hD'⟩ := hj s
      filter_upwards [hB.eventually_lt_const
          (show c*gaussian 1 0 t < p+2*δ by change f t < _; linarith only [hf',hd]),
        hD.eventually_lt_const
          (show c*gaussian 1 1 s < p+2*δ by change g s < _; linarith only [hg',hd])]
        with N hn hm' k l hkl
      rcases min_lt_iff.mp hkl with hx | hy
      · have hx' := hf.mono.reflect_lt (lt_of_lt_of_eq hx hf'.symm)
        exact (hm N k l _ l (round_right hx'.le) le_rfl).trans_lt ((hB' N l).trans_lt hn)
      · have hy' := hg.mono.reflect_lt (lt_of_lt_of_eq hy hg'.symm)
        exact (hm N k l k _ le_rfl (round_right hy'.le)).trans_lt ((hD' N k).trans_lt hm')
    filter_upwards [ht.eventually_lt_const (show c < p+2*δ by linarith only [not_lt.mp h₀,hd])]
      with N hn k l _
    exact (hu N k l).trans_lt hn
  obtain ⟨S,hs,hS⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=c)).elim_nhds_subcover
    (fun x => Metric.ball x δ) (fun x _ => Metric.ball_mem_nhds x hd)
  have hnear : ∀ᶠ N : ℕ in atTop, ∀ x ∈ S, ∀ k l, |F N k l - x| < δ →
      |A N k l - F N k l| < 3*δ := by
    refine (eventually_all_finset _).mpr (fun x hx => ?_)
    filter_upwards [low x (hs x hx),high x (hs x hx)] with N ha hb k l hw
    obtain ⟨h₁,h₂⟩ := abs_lt.mp hw
    have hh := ha k l (by linarith only [h₁])
    have hhh := hb k l (by linarith only [h₂])
    rw [abs_lt]
    constructor <;> linarith only [h₁,h₂,hh,hhh]
  filter_upwards [hnear] with N hn k l
  have hmem : F N k l ∈ Set.Icc 0 c :=
    ⟨le_min (hf.mem _).1 (hg.mem _).1, (min_le_left _ _).trans (hf.mem _).2⟩
  obtain ⟨x,hx⟩ := Set.mem_iUnion.mp (hS hmem)
  obtain ⟨hx,hx'⟩ := Set.mem_iUnion.mp hx
  rw [Metric.mem_ball,Real.dist_eq] at hx'
  rw [mul_min_of_nonneg _ _ hc]
  change |A N k l - F N k l| < ε
  exact (hn x hx k l hx').trans_eq (by unfold δ; ring)

end Collatz.Phase
