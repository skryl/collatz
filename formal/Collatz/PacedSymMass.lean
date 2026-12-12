import Collatz.PacedSymLanding
import Collatz.BarrierPlanSubmass
import Collatz.BarrierPlanMass

/-!
# The improved first-landing estimate at limiting densities

The tail includes all branches absent at the low states. It imposes
no cutoff on the peak of a trajectory starting from a low state.
-/

namespace Collatz.Barrier.Strong.Sym

open Finset Filter Topology Collatz.Mean Collatz.Branch
open scoped Classical

theorem limiting_landing (h : UniformRate) (c : ℝ) (hc : 1 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℕ, ∀ A : Finset ℕ, ∀ h : ℝ,
    HasDensity (BadLanding R A) h →
      h ≤ K * c^R * ((964898/1000000:ℝ)^R + A.card / (2:ℝ)^R) :=
  Plan.limiting_landing relay relay_suitable (relay_rate h) c hc

theorem forward (h : UniformRate) (c : ℝ) (hc : 1 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℕ, ∀ X ≥ 2^R, ∀ P : ℕ → Prop,
      (∀ n, P n → P (shortcut n)) → (count P X : ℝ) ≤
        K * X * c^R * ((964898/1000000:ℝ)^R + count P (2^R) / (2:ℝ)^R) :=
  Plan.forward relay relay_suitable (relay_rate h) c hc

theorem powers_bound (R : ℕ) (hR : 1 ≤ R) :
    ((powers R).card:ℝ) / 2^R ≤ 2*(964898/1000000:ℝ)^R :=
  Plan.powers_bound relay relay_suitable R hR

theorem mass_tail (h : UniformRate) (r : ℝ) (hr : 964898/1000000 < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ R ≥ 8, ∀ a : ℕ → ℝ, ∀ b : ℝ,
      (∀ j, HasDensity (Member j) (a j)) → HasDensity Reaches b →
      b - (∑ j ∈ tags (2^R), a j) ∈ Set.Icc (0:ℝ) (K*r^R) :=
  Plan.mass_tail relay relay_suitable (relay_rate h) r hr

theorem component_tail (h : UniformRate) (r : ℝ) (hr : 964898/1000000 < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ R ≥ 8, ∀ a : ℕ → ℝ,
    (∀ m, HasDensity (Component m) (a m)) →
    1 - (∑ m ∈ range (2^R+1), a m) ∈ Set.Icc (0:ℝ) (K*r^R) :=
  Plan.component_tail relay relay_suitable (relay_rate h) r hr


theorem labels_card (h : UniformRate) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, ∀ f : ℕ → ℕ, Persistent f →
      (((Icc 1 (2^q)).image f).card:ℝ) ≤ C * (1929796/1000000:ℝ)^q := by
  rw [show (1929796/1000000:ℝ) = 2*relay.localBase by norm_num [relay, Plan.Paced.Cadence.relay]]
  exact Plan.labels_card relay relay_suitable (relay_rate h)

theorem tags_card (h : UniformRate) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ,
      ((tags (2^q)).card:ℝ) ≤ C * (1929796/1000000:ℝ)^q := by
  rw [show (1929796/1000000:ℝ) = 2*relay.localBase by norm_num [relay, Plan.Paced.Cadence.relay]]
  exact Plan.tags_card relay relay_suitable (relay_rate h)

theorem terminal_compressed (h : UniformRate) (r : ℝ) (hr : 964898/1000000 < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ R ≥ 8, ∀ {a p : ℕ → ℝ} {u v : ℝ},
      (∀ j, HasDensity (Member j) (a j)) → HasDensity Reaches v →
      (∀ j, 0 ≤ p j) → (∀ j, p j ≤ a j) → HasSum p u →
      u ≤ K*r^R + Real.sqrt (K*(1929796/1000000:ℝ)^R * ∑' j, p j ^ 2) := by
  rw [show (1929796/1000000:ℝ) = 2*relay.localBase by norm_num [relay, Plan.Paced.Cadence.relay]]
  exact Plan.terminal_compressed relay relay_suitable (relay_rate h) r hr

theorem submass_compressed (h : UniformRate) (r : ℝ) (hr : 964898/1000000 < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ R ≥ 8, ∀ {a p : ℕ → ℝ} {u : ℝ},
      (∀ m, HasDensity (Component m) (a m)) → HasSum a 1 →
      (∀ m, 0 ≤ p m) → (∀ m, p m ≤ a m) → HasSum p u →
      u ≤ K*r^R + Real.sqrt (K*(1929796/1000000:ℝ)^R * ∑' m, p m ^ 2) := by
  rw [show (1929796/1000000:ℝ) = 2*relay.localBase by norm_num [relay, Plan.Paced.Cadence.relay]]
  exact Plan.submass_compressed relay relay_suitable (relay_rate h) r hr

end Collatz.Barrier.Strong.Sym
