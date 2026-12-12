import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Two finite telescopes for the digit averaging estimate

The index type can encode an arbitrary input and a horizon. The time bound
is independent of the input, with no common probability space required.
-/

namespace Collatz.Carry

variable {ι : Type*} {time : ι → ℕ}

private theorem inner {v e : ι → ℕ → ℝ} {R : ι → ℝ} {c C : ℝ} {k : ℕ}
    (hc : 0 ≤ c) (hC : 0 ≤ C)
    (mono : ∀ i, Monotone (v i))
    (he : ∀ i b, e i b ∈ Set.Icc (0:ℝ) 1)
    (step : ∀ b : ℕ, 1 ≤ b → ∃ K b' T : ℕ, 1 ≤ b' ∧ ∀ i, T ≤ time i →
      R i ≤ c * (v i K - v i k) + C * (e i b' - e i b))
    (m : ℕ) :
    ∃ K b T : ℕ, k ≤ K ∧ 1 ≤ b ∧ ∀ i, T ≤ time i →
       (m : ℝ) * (R i - c * (v i K - v i k)) ≤ C * e i b := by
  induction m with
  | zero =>
    refine ⟨k, 1, 0, le_rfl, le_rfl, fun i _ => ?_⟩
    simpa using mul_nonneg hC (he i 1).1
  | succ m ih =>
    obtain ⟨K,b,T,hK,hb,hprev⟩ := ih
    obtain ⟨K',b',T',hb',hnext⟩ := step b hb
    refine ⟨max K K', b', max T T', hK.trans (le_max_left _ _), hb', fun i hi => ?_⟩
    obtain ⟨ht,ht'⟩ := max_le_iff.mp hi
    have h1 := mul_le_mul_of_nonneg_left (mono i (le_max_left K K'))
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hc)
    have h2 := mul_le_mul_of_nonneg_left (mono i (le_max_right K K')) hc
    rw [Nat.cast_succ]
    linarith only [h1, h2, hprev i ht, hnext i ht']

private theorem outer {v : ι → ℕ → ℝ} {R : ι → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hv : ∀ i k, v i k ∈ Set.Icc (0:ℝ) 1)
    (step : ∀ k : ℕ, 1 ≤ k → ∃ K T : ℕ, k ≤ K ∧ ∀ i, T ≤ time i →
       R i ≤ c * (v i K - v i k))
    (m : ℕ) : ∃ K T : ℕ, 1 ≤ K ∧ ∀ i, T ≤ time i → (m : ℝ) * R i ≤ c * v i K := by
  induction m with
  | zero =>
    refine ⟨1, 0, le_rfl, fun i _ => ?_⟩
    simpa using mul_nonneg hc (hv i 1).1
  | succ m ih =>
    obtain ⟨k,T,hk,hprev⟩ := ih
    obtain ⟨K,T',hK,hnext⟩ := step k hk
    refine ⟨K, max T T', hk.trans hK, fun i hi => ?_⟩
    obtain ⟨ht,ht'⟩ := max_le_iff.mp hi
    rw [Nat.cast_succ]
    linarith only [hprev i ht, hnext i ht']

private theorem telescope_bound {m : ℕ} {x c t δ : ℝ}
    (hδ : 0 < δ) (hc : 0 ≤ c) (hm : c / δ < m) (ht : t ≤ 1)
    (h : (m : ℝ) * x ≤ c * t) : x ≤ δ := by
  have hm' : 0 < (m : ℝ) := (div_nonneg hc hδ.le).trans_lt hm
  apply (mul_le_mul_iff_right₀ hm').mp
  exact h.trans <| (mul_le_of_le_one_right hc ht).trans ((div_lt_iff₀ hδ).mp hm).le

/-- Two telescoping selections suffice even when the coefficient of the inner
difference depends arbitrarily on the outer scale and tolerance. -/
theorem two_scales (v : ι → ℕ → ℝ) (e : ι → ℕ → ℕ → ℝ) (R : ι → ℝ) (c : ℝ)
    (hc : 0 ≤ c) (hv : ∀ i k, v i k ∈ Set.Icc (0:ℝ) 1)
    (he : ∀ i k b, e i k b ∈ Set.Icc (0:ℝ) 1)
    (mono : ∀ i, Monotone (v i))
    (step : ∀ k : ℕ, 1 ≤ k → ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧
       ∀ b : ℕ, 1 ≤ b → ∃ K b' T : ℕ, 1 ≤ b' ∧ ∀ i, T ≤ time i →
         R i ≤ η + c * (v i K - v i k) + C * (e i k b' - e i k b))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ T : ℕ, ∀ i, T ≤ time i → R i ≤ ε := by
  have hδ : 0 < ε / 3 := by linarith
  have next (k : ℕ) (hk : 1 ≤ k) :
      ∃ K T : ℕ, k ≤ K ∧ ∀ i, T ≤ time i →
         R i - 2 * (ε/3) ≤ c * (v i K - v i k) := by
    obtain ⟨C,hC,hstep⟩ := step k hk _ hδ
    obtain ⟨m,hm⟩ := exists_nat_gt (C / (ε/3))
    have hstep' (b : ℕ) (hb : 1 ≤ b) :
        ∃ K b' T : ℕ, 1 ≤ b' ∧ ∀ i, T ≤ time i →
          R i - ε/3 ≤ c * (v i K - v i k) + C * (e i k b' - e i k b) := by
      obtain ⟨K,b',T,hb',hw⟩ := hstep b hb
      exact ⟨K,b',T,hb',fun i hi => by linarith only [hw i hi]⟩
    obtain ⟨K,b,T,hK,_,hw⟩ := inner (R := fun i => R i - ε/3)
      (e := fun i => e i k) hc hC mono (fun i => he i k) hstep' m
    refine ⟨K,T,hK,fun i hi => ?_⟩
    have h := telescope_bound hδ hC hm (he i k b).2 (hw i hi)
    linarith only [h]
  obtain ⟨m,hm⟩ := exists_nat_gt (c / (ε/3))
  obtain ⟨K,T,_,hw⟩ := outer (R := fun i => R i - 2 * (ε/3)) hc hv next m
  refine ⟨T, fun i hi => ?_⟩
  have h := telescope_bound hδ hc hm (hv i K).2 (hw i hi)
  linarith only [h]

end Collatz.Carry
