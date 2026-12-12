import Collatz.StrongStage
import Collatz.StrongTransferSharp
import Collatz.StrongTransferSubmass
import Collatz.StrongImageTrace
import Collatz.BranchApplication

/-!
# Descent and joint image bounds from the two-segment estimate
-/

namespace Collatz.Barrier.Strong

open Finset Function
open scoped Classical

open Mean Branch Trace Filter Topology

/-- A power saving in the target at the same ordinary deadline. -/
theorem ordinary :
    ∃ K : ℝ, 0 < K ∧ ∀ B > 0, ∀ X : ℕ,
      (Deadline.stalled B X).card * (B:ℝ)^(100631/2000000:ℝ) ≤ K * X :=
  Sharp.barrier_adaptive stage

theorem strict_gain : 1 - parityEntropy + 1/3700 < 100631/2000000 := by
  linarith only [entropy_cost]

/-- A first visit by 128 times the bit length, with a prescribed exceptional set. -/
theorem landing (c : ℝ) (hc : 1 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℕ, ∀ X ≥ 2^R, ∀ A : Finset ℕ,
      (((Icc 1 X).filter (Descent.Rejected R A (128*(X.log2+1)))).card : ℝ) ≤
        K * X * c^R * ((9657251/10000000:ℝ)^R + A.card / (2:ℝ)^R) :=
  Sharp.uniform_landing stage c hc

/-- Keep both coordinates on every translated interval. -/
theorem images :
    ∃ K : ℝ, 0 < K ∧ ∀ k s t : ℕ, 158*k ≤ 14*t →
      ((jointImage t s k).card:ℝ) ≤ K*(19314502/10000000:ℝ)^k :=
  image_fast_rate uniform

/-- At the shorter schedule both tests have exponentially smaller budgets. -/
theorem traces :
    Tendsto (fun k : ℕ => (octaveBudget traceLength k : ℝ) /
      (2:ℝ)^((parityEntropy - 1/3700)*k)) atTop (𝓝 0) ∧
    ((CompressedStability traceLength ∧ CompressedIntervals traceLength) ↔ Conjecture) :=
  ⟨trace_saving uniform, (trace_test uniform).2⟩

/-- Both countable mass distributions have finite sums of powers below one.
The sum of the component masses is one and that of the terminal masses is
the mass of the component containing one. -/
theorem mass_powers :
    ∃ a b : ℕ → ℝ, (∀ j, HasDensity (Member j) (a j)) ∧
      (∀ m, HasDensity (Component m) (b m)) ∧ HasSum a (b 1) ∧ HasSum b 1 ∧
      ∀ p : ℝ, 9496845/10000000 ≤ p → p < 1 →
        Summable (fun j => (a j)^p) ∧ Summable (fun m => (b m)^p) := by
  obtain ⟨a,ha⟩ := exists_masses
  obtain ⟨b,hb,hd,hc,_⟩ := component_law
  have ht := fun j => (ha j).1
  exact ⟨a,b,ht,hc,branch_sum ht hd,hb,fun _ hp hl =>
    ⟨terminal_power_sum_of_order stage hp hl ht, component_power_sum_of_order stage hp hl hc⟩⟩

/-- The last 12k states of a finite simple trajectory may leave the
trajectory before its selected endpoint. All earlier visits inject. -/
theorem visits :
    ∃ K : ℝ, 0 < K ∧ ∀ x L s k : ℕ,
      Set.InjOn (fun i : ℕ => shortcut^[i] x) {i : ℕ | i < L} →
      (((range L).filter fun i => shortcut^[i] x ∈ Ico s (s+2^k)).card : ℝ) ≤
        K*(19314502/10000000:ℝ)^k + ↑(12*k : ℕ) := by
  obtain ⟨K,hK,h⟩ := image_fast uniform
  refine ⟨K,hK,fun x L s k hs => ?_⟩
  apply (Nat.cast_le (α := ℝ) |>.mpr (simple_visits x L (12*k) s k hs)).trans
  rw [Nat.cast_add]
  exact add_le_add (h _ _ _ le_rfl) le_rfl

/-- Periodic points from all cycles can be counted together. -/
theorem periodic :
    ∃ K : ℝ, 0 < K ∧ ∀ (A : Finset ℕ) (s k : ℕ), A ⊆ Ico s (s+2^k) →
      (∀ x ∈ A, ∃ j : ℕ, 0 < j ∧ shortcut^[j] x = x) →
      (A.card : ℝ) ≤ K*(19314502/10000000:ℝ)^k := by
  obtain ⟨K,hK,h⟩ := image_fast uniform
  refine ⟨K,hK,fun A s k ha hp => ?_⟩
  apply le_trans _ (h k s (12*k) le_rfl)
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun n => (shortcut^[12*k] n, oddInputs (12*k) n))
  · exact fun x hx => mem_image.mpr ⟨x,ha hx,rfl⟩
  · exact fun _ hx _ hy he => periodic_inj A (12*k) hp hx hy (congrArg Prod.fst he)

end Collatz.Barrier.Strong
