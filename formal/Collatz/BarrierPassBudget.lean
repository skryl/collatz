import Collatz.PassageUniform

/-!
# Transfer of a modified finite estimate

The induction here isolates the finite input in Passage.uniform_power.
Both the digit schedule and its error budget are unchanged.
-/

namespace Collatz.Barrier.Fast

open Finset Collatz.Passage
open scoped Classical

theorem from_base (a : ℕ) (ha : 0 < a) :
    ∃ D : ℝ, 0 ≤ D ∧ ∃ V₀ : ℕ, ∀ V ≥ V₀, ∀ R : ℕ, 0 < R → R ≤ V →
      ∀ (A : Finset ℕ) (B : ℝ), 0 ≤ B →
        (∀ x ≤ 2*V, ∀ N : ℕ, 2^R ≤ N → N ≤ 2^x → avg N (loss R A (128*x)) ≤ B) →
          ∀ x N : ℕ, 2^R ≤ N → N ≤ 2^x → avg N (loss R A (128*x)) ≤ B + D/(V:ℝ)^a := by
  obtain ⟨C, hc, k₀, hC⟩ := power_error (a+1)
  let c := 100^(10*(a+1+1))
  obtain ⟨D, hd, V₀, hD⟩ := budget a c k₀ ha C hc
  refine ⟨D, hd, V₀, ?_⟩
  intro V hV R hR hr A B hb hbase
  have hp : (0:ℝ) < V := Nat.cast_pos.mpr (by omega)
  let F := B + D / (V:ℝ)^a
  have hsmall (y : ℕ) (hy : V ≤ y) : B ≤ F - D / (y:ℝ)^a := by
    have h : D / (y:ℝ)^a ≤ D / (V:ℝ)^a := by
      apply div_le_div_of_nonneg_left hd (by positivity)
      gcongr
    unfold F
    linarith only [h]
  suffices h : ∀ x : ℕ, V ≤ x → ∀ N : ℕ, 2^R ≤ N → N ≤ 2^x →
      avg N (loss R A (128*x)) ≤ F - D / (x:ℝ)^a by
    intro x N hl hu
    rcases le_total x V with hx | hx
    · exact (hbase x (by omega) N hl hu).trans
        (le_add_of_nonneg_right (by positivity))
    exact (h x hx N hl hu).trans (sub_le_self _ (by positivity))
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro hv N hl hu
    by_cases hx : x ≤ 2*V
    · exact (hbase x hx N hl hu).trans (hsmall _ hv)
    by_cases hn : N ≤ 2^(x-1)
    · have h₁ := (loss_mono R A (128*(x-1)) (128*x) N (by omega)).trans
        (ih (x-1) (by omega) (by omega) N hl hn)
      apply h₁.trans
      apply sub_le_sub_left
      have hp' : 0 < x-1 := by omega
      apply div_le_div_of_nonneg_left hd (by positivity)
      gcongr
      omega
    obtain ⟨k, hk, hk₀, ht, hy, he⟩ := hD V hV x (by omega)
    have hi := ih (x-k/32) (by omega) hy
    apply (step x R N k (c*k) A (Nat.le_of_not_ge hn) hu hk (by omega)
      (hb.trans (hsmall _ hy)) hi).trans
    apply (add_le_add_right (hC k hk₀) _).trans
    linarith only [he]

end Collatz.Barrier.Fast
