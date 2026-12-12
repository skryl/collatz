import Collatz.AdditiveResidues
import Collatz.AdditiveSeparate
import Collatz.AdditiveSlow

/-!
# Uniform Fourier cancellation for families stable under dilation
-/

namespace Collatz.Additive

open Finset Filter Topology Mean Passage
open scoped Classical

variable {ι : Type} {f : ι → ℕ → ℝ}

/-- Passing from q complete residue classes to the original length
costs the difference between the two chosen dilations and one block. -/
private theorem finish {N M q Q : ℕ} (δ : ℝ) (hd : 0 < δ)
    (h₁ : q*M ≤ N) (h₂ : N ≤ Q*M+Q) (h₃ : (Q:ℝ) ≤ (1+δ)*q)
    (h₄ : (Q:ℝ) ≤ δ*N) (F : ℕ → ℂ) (hf : ∀ n, ‖F n‖ ≤ 1)
    (z : ℂ) (hz : ‖z‖ = 1)
    (h : ‖∑ n ∈ range (q*M), F n * z^n‖ ≤
      q*(‖∑ n ∈ range M, F n * (z^q)^n‖ + δ*M))
    (hs : ‖∑ n ∈ range M, F n * (z^q)^n‖ ≤ δ*M) :
    ‖∑ n ∈ range N, F n * z^n‖ ≤ 4*δ*N := by
  have ha : (q:ℝ)*M ≤ N := by exact_mod_cast h₁
  have hb : (N:ℝ) ≤ Q*M+(Q:ℝ) := by exact_mod_cast h₂
  apply (tail F hf z hz h₁).trans
  apply (add_le_add_left h _).trans
  rw [Nat.cast_mul]
  linarith only [hb,h₄,mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg M),
    mul_le_mul_of_nonneg_left ha hd.le,mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg q)]

private theorem middle (h : Regular f) (δ : ℝ) (hd : 0 < δ)
    (S : Finset ℕ) {Q : ℕ} (hQ : 0 < Q)
    (hs : ∀ q ∈ S, Power23 q ∧ q ≤ Q ∧ (Q:ℝ) ≤ (1+δ)*q)
    (hk : 2 < (S.card:ℝ)*δ^2) :
    ∀ᶠ N : ℕ in atTop, ∀ i : ι, ∀ μ ∈ Set.Icc (0:ℝ) 1, ∀ z : ℂ, ‖z‖ = 1 →
      (Q:ℝ)*‖1-z‖ ≤ 1/2 → 8*(Q:ℝ)*S.card ≤ N*‖1-z‖ →
      ‖∑ n ∈ range N, centered (f i) μ n * z^n‖ ≤ 4*δ*N := by
  have hM : ∀ᶠ M in atTop, ∀ q ∈ S, ∀ i : ι, ∀ μ : ℝ, ∀ z : ℂ, ‖z‖ = 1 →
      ‖∑ n ∈ range (q*M), centered (f i) μ n * z^n‖ ≤
        q*(‖∑ n ∈ range M, centered (f i) μ n * (z^q)^n‖ + δ*M) :=
    (eventually_all_finset S).2 fun q hq => h.residues q (hs q hq).1 δ hd
  obtain ⟨L,hL⟩ := eventually_atTop.1 hM
  obtain ⟨K,hK⟩ := exists_nat_gt ((Q:ℝ)/δ)
  filter_upwards [eventually_ge_atTop (L*Q),eventually_ge_atTop Q,eventually_ge_atTop K]
    with N hn hN hn'
  intro i μ hμ z hz hu hl
  have hf := centered_le (h.bound i) hμ
  obtain ⟨q,hq,hsmall⟩ := find_small S (fun j hj => (hs j hj).2.1)
    (rank_bounds hQ hN).1 _ hf hd hk hz hu (scaled_distance hQ hN _ z hl)
  have h₁ := (Nat.mul_le_mul_right (N/Q) (hs q hq).2.1).trans (Nat.mul_div_le _ _)
  have h₂ : N ≤ Q*(N/Q)+Q := by
    have := Nat.mod_lt N hQ
    have := Nat.div_add_mod N Q
    omega
  have h₄ := (div_le_iff₀' hd).mp (hK.le.trans (Nat.cast_le.mpr hn'))
  exact finish δ hd h₁ h₂ (hs q hq).2.2 h₄ _ hf z hz
    (hL _ ((Nat.le_div_iff_mul_le hQ).2 hn) q hq i μ z hz) hsmall

/-- The center is the actual empirical mean. The estimate holds
simultaneously for every index in an arbitrary regular family. -/
theorem Regular.fourier (h : Regular f) (ε : ℝ) (he : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ i : ι, ∀ z : ℂ, ‖z‖ = 1 →
      ‖∑ n ∈ range N, ((f i n - avg N (f i) : ℝ):ℂ) * z^n‖ ≤ ε*N := by
  let δ := ε/4
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨k,hk⟩ := exists_nat_gt (2/δ^2)
  obtain ⟨S,Q,hS,hQ,hs⟩ := powers k δ hd
  have hlarge : 2 < (S.card:ℝ)*δ^2 := by
    rw [hS]
    exact (div_lt_iff₀ (by positivity)).1 hk
  have hc : 0 < (S.card:ℝ) := by rw [hS]; exact lt_trans (by positivity) hk
  have hpos := hQ.pos
  obtain ⟨L,hL⟩ := h.slow (8*Q*S.card) ε (by positivity) he
  apply eventually_atTop.1
  filter_upwards [eventually_ge_atTop L, h.high Q hpos ε he,
    middle h δ hd S hpos hs hlarge] with N hn ha hb
  intro i z hz
  have hm := avg_bound N (f i) (h.bound i)
  rcases le_total ((N:ℝ)*‖1-z‖) (8*Q*S.card) with hlo|hmt
  · exact hL _ hn i z hz hlo
  rcases le_total (1/2:ℝ) (Q*‖1-z‖) with hhi|hmu
  · exact ha i _ hm z hz hhi
  · exact (hb i _ hm z hz hmu hmt).trans_eq (by unfold δ; ring)

/-- One threshold suffices for all labels invariant above B, even
when centering by their natural means instead of the empirical mean. -/
theorem fourier (B : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ g : ℕ → ℝ, Label B g →
      ∀ μ : ℝ, Tendsto (fun n => avg n g) atTop (𝓝 μ) →
      ∀ z : ℂ, ‖z‖ = 1 → ‖∑ n ∈ range N, ((g n-μ:ℝ):ℂ) * z^n‖ ≤ ε*N := by
  obtain ⟨K,hK⟩ := (regular_label B).fourier (ε/2) (by positivity)
  obtain ⟨L,hL⟩ := uniform_mean B (ε/2) (by positivity)
  refine ⟨max K L, fun N hn g hg μ hμ z hz => ?_⟩
  obtain ⟨hk,hl⟩ := max_le_iff.mp hn
  have ha := hK N hk ⟨g,hg⟩ z hz
  have hb := hL N hl g hg μ hμ
  let c := avg N g
  have hc : ‖∑ n ∈ range N, ((c-μ:ℝ):ℂ) * z^n‖ ≤ ε/2*N := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _ ∈ range N, ε/2 := by
        apply sum_le_sum
        intro n _
        rw [norm_mul,norm_pow,hz,one_pow,mul_one,Complex.norm_real,Real.norm_eq_abs]
        exact hb
      _ = _ := by rw [sum_const,card_range,nsmul_eq_mul,mul_comm]
  have hx (n : ℕ) : ((g n-μ:ℝ):ℂ) = ((g n-c:ℝ):ℂ) + ((c-μ:ℝ):ℂ) := by
    rw [← Complex.ofReal_add,sub_add_sub_cancel]
  simp_rw [hx,add_mul,sum_add_distrib]
  exact (norm_add_le _ _).trans ((add_le_add ha hc).trans_eq (by ring))

end Collatz.Additive
