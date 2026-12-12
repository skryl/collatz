import Collatz.StrongEmpiricalTail
import Collatz.ClockAllWidths

/-!
# Summable errors uniformly over branch-dependent clocks
-/

namespace Collatz.Barrier.Strong

open Finset Filter Topology Collatz.Mean Collatz.Branch Collatz.Clock
open scoped Classical

theorem Ledger.uniform_clock {P : ℕ → ℕ → Prop} {f : ℕ → ℕ} (h : Ledger P f)
    (hr : Rate) {p : ℝ} (hp : 9496845/10000000 ≤ p) (hl : p < 1)
    {a : ℕ → ℝ} (hd : ∀ i, HasDensity (P i) (a i))
    (ha : Summable (fun i => (a i)^p))
    {u v : ℕ → ℝ} {E : ℕ → ℕ → ℕ → Prop} (hs : ∀ i, 0 < rate (u i) (v i))
    (ht : ∀ i, ∃ R s, Tracks R (u i) (v i) (P i) s (E i))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ k : ℕ → ℕ,
      let err := fun i => |(count (E i (k i)) N : ℝ)/N -
        a i * gaussian (u i) (v i) (displacement (u i) (v i) N (k i))|^p
      Summable err ∧ (∑' i, err i) < ε := by
  let err (N : ℕ) (k : ℕ → ℕ) (i : ℕ) := |(count (E i (k i)) N : ℝ)/N -
    a i * gaussian (u i) (v i) (displacement (u i) (v i) N (k i))|^p
  let b N i := (sample P N i)^p + (a i)^p
  have hp₀ : 0 < p := by linarith
  have hI (i : ℕ) : a i ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨ge_of_tendsto' (hd i) fun _ => by positivity,
      le_of_tendsto' (hd i) fun N => ?_⟩
    exact div_le_one_of_le₀ (by exact_mod_cast Collatz.count_le (P i) N) (by positivity)
  have hb (N : ℕ) : Summable (b N) := by
    apply Summable.add _ ha
    apply summable_of_ne_finset_zero (s := labels f (0+N))
    intro i hi
    have hn : N ≤ 2^(0+N) := by rw [zero_add]; exact Nat.lt_two_pow_self.le
    rw [h.support hn hi,Real.zero_rpow hp₀.ne']
  have hlo (N k i) : 0 ≤ err N k i := by unfold err; positivity
  have hhi (N k i) : err N k i ≤ b N i := by
    obtain ⟨R,s,htr⟩ := ht i
    let G := gaussian (u i) (v i) (displacement (u i) (v i) N (k i))
    have hg : G ∈ Set.Icc (0:ℝ) 1 := (gaussian_curve htr.nontrivial).mem _
    have hc : (count (E i (k i)) N:ℝ)/N ≤ sample P N i :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (count_mono
        fun n _ _ hm => ((htr.event _ n).mp hm).1)) (by positivity)
    have hn : 0 ≤ sample P N i := by unfold sample; positivity
    apply le_trans _ (Real.rpow_add_le_add_rpow hn (hI i).1 hp₀.le hl.le)
    apply Real.rpow_le_rpow (abs_nonneg _) _ hp₀.le
    have h₀ : 0 ≤ (count (E i (k i)) N:ℝ)/N := by positivity
    change |(count (E i (k i)) N:ℝ)/N - a i * G| ≤ _
    rw [abs_le]
    constructor <;> linarith only [hc,hn,h₀,(hI i).1,
      mul_nonneg (hI i).1 hg.1, mul_le_of_le_one_right (hI i).1 hg.2]
  have he (i : ℕ) (d : ℝ) (hd' : 0 < d) : ∀ᶠ N in atTop, ∀ k, err N k i ≤ d := by
    obtain ⟨R,s,htr⟩ := ht i
    have h₁ : 0 < d^(p⁻¹) := by positivity
    filter_upwards [htr.uniform (hI i) (hd i) (hs i) h₁] with N hn k
    exact (Real.rpow_le_rpow (abs_nonneg _) (hn (k i)).le hp₀.le).trans_eq
      (Real.rpow_inv_rpow hd'.le hp₀.ne')
  have hc (i : ℕ) : Tendsto (fun N => b N i) atTop (𝓝 ((a i)^p + (a i)^p)) :=
    ((hd i).rpow_const (.inr hp₀.le)).add_const _
  have hm : Tendsto (fun N => ∑' i, b N i) atTop
      (𝓝 (∑' i, ((a i)^p + (a i)^p))) := by
    rw [ha.tsum_add ha]
    refine ((h.power_limit hr hp hl hd ha).add_const _).congr fun N => ?_
    exact (((hb N).sub ha).congr (fun i => by simp [b]) |>.tsum_add ha).symm
  filter_upwards [Empirical.uniform_sum hb (ha.add ha) hc hm hlo hhi he hε] with N hn k
  exact ⟨Summable.of_nonneg_of_le (hlo N k) (hhi N k) (hb N),hn k⟩

end Collatz.Barrier.Strong
