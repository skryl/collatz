import Collatz.AdditiveCenters

/-!
# Packing two parameters in the unit square

A uniform bound for each row sum controls the sum along the diagonal
when the row changes with two Lipschitz parameters. One row suffices
for each occupied ball in a fixed finite cover.
-/

namespace Collatz.Additive

open Finset

/-- The row allowance depends only on the required diagonal error. -/
theorem packed_rows (ε : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (N : ℕ) (a b : ℕ → ℝ) (E : ℕ → ℕ → ℝ),
      (∀ s, a s ∈ Set.Icc (0:ℝ) 1) →
      (∀ s, b s ∈ Set.Icc (0:ℝ) 1) →
      (∀ s t, 0 ≤ E s t) →
      (∀ s, ∑ t ∈ range N, E s t ≤ δ * N^2) →
      (∀ s t, E t t ≤ E s t + 2*N*(|a t-a s|+|b t-b s|)) →
      ∑ t ∈ range N, E t t ≤ ε * N^2 := by
  classical
  have hc : IsCompact ((Set.Icc (0:ℝ) 1) ×ˢ (Set.Icc (0:ℝ) 1)) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨S, -, hf, hcov⟩ := hc.finite_cover_balls (show 0 < ε/16 by positivity)
  let R := hf.toFinset
  let δ := ε/2 / ((R.card : ℝ) + 1)
  have hd : 0 < δ := by unfold δ; positivity
  have hbudget : (R.card : ℝ) * δ ≤ ε/2 := by
    have h : (R.card : ℝ) + 1 ≠ 0 := by positivity
    calc
      _ ≤ ((R.card : ℝ) + 1) * δ := by gcongr; linarith
      _ = ε/2 := mul_div_cancel₀ _ h
  refine ⟨δ, hd, ?_⟩
  intro N a b E ha hb hn hr hdiag
  let p (t : ℕ) := (a t, b t)
  let rep (z : ℝ × ℝ) := Classical.epsilon (fun s => dist (p s) z < ε/16)
  have hpoint (t : ℕ) :
      E t t ≤ (∑ z ∈ R, E (rep z) t) + ε/2 * N := by
    obtain ⟨z, hz⟩ := Set.mem_iUnion.mp (hcov (show p t ∈ _ from ⟨ha t, hb t⟩))
    obtain ⟨hS, ht⟩ := Set.mem_iUnion.mp hz
    have hzR : z ∈ R := hf.mem_toFinset.mpr hS
    have htz := Metric.mem_ball.mp ht
    have hsz : dist (p (rep z)) z < ε/16 :=
      Classical.epsilon_spec (p := fun s => dist (p s) z < ε/16) ⟨t, htz⟩
    have hdif : dist (p t) (p (rep z)) < ε/8 := by
      rw [dist_comm (p (rep z)) z] at hsz
      linarith [dist_triangle (p t) z (p (rep z))]
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff] at hdif
    have hab : |a t-a (rep z)|+|b t-b (rep z)| ≤ ε/4 := by
      dsimp [p] at hdif
      linarith [hdif.1, hdif.2]
    refine (hdiag (rep z) t).trans (add_le_add ?_ ?_)
    · exact single_le_sum (fun w _ => hn (rep w) t) hzR
    · exact (mul_le_mul_of_nonneg_left hab (by positivity : (0:ℝ) ≤ 2*N)).trans_eq
        (by ring)
  calc
    _ ≤ ∑ t ∈ range N, ((∑ z ∈ R, E (rep z) t) + ε/2 * N) :=
      sum_le_sum fun t _ => hpoint t
    _ = (∑ z ∈ R, ∑ t ∈ range N, E (rep z) t) + N * (ε/2 * N) := by
      rw [sum_add_distrib, sum_comm, sum_const, card_range, nsmul_eq_mul]
    _ ≤ (∑ _z ∈ R, δ * N^2) + N * (ε/2 * N) :=
      add_le_add_left (sum_le_sum fun z _ => hr (rep z)) _
    _ = ((R.card:ℝ) * δ + ε/2) * N^2 := by
      rw [sum_const, nsmul_eq_mul]
      ring
    _ ≤ ε * N^2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

end Collatz.Additive
