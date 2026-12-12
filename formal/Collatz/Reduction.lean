import Collatz.Budget
import Collatz.Gaps
import Collatz.PrefixTransfer

/-!
# Conditional window reduction

This file isolates the mathematical estimates still to formalize. They
are ordinary propositions used as hypotheses, never global assumptions.
A prefix length is a fixed positive fraction of the binary digit count,
rounded down. All finite counts use the same positive-anchor convention.
-/

namespace Collatz

/-- Window length at a specified positive coefficient, with the natural logarithm. -/
noncomputable def criticalWidth (A : ℝ) (X : ℕ) : ℕ :=
  ⌊Real.exp (A * Real.sqrt (Real.log X))⌋₊

theorem criticalWidth_pos {A : ℝ} (hA : 0 ≤ A) (X : ℕ) : 1 ≤ criticalWidth A X := by
  apply Nat.le_floor
  rw [Nat.cast_one]
  exact Real.one_le_exp_iff.mpr (mul_nonneg hA (Real.sqrt_nonneg _))

/-- Arbitrarily small missed fractions at arbitrarily large samples. -/
def SparseWindows (D : ℕ → ℕ) : Prop :=
  ∀ d N : ℕ, ∃ X ≥ N, d * count (Misses (D X)) X < X

/-- The denominator q is fixed independently of X. -/
def prefixLength (q X : ℕ) : ℕ := X.log2 / q

theorem prefixLength_bound (q : ℕ) {X : ℕ} (h : 0 < X) :
    2 ^ prefixLength q X ≤ X :=
  (Nat.le_log2 (Nat.ne_of_gt h)).mp (Nat.div_le_self _ _)

/-- Given a positive lower density of failures, find a prefix length at
which every full binary class still has a positive proportion of failures.
This is the arithmetic transfer estimate. -/
def UniformPrefixTransfer : Prop :=
  PositiveLowerDensity Fails → ∃ q b X₀ : ℕ, 2 ≤ q ∧ 0 < b ∧
    ∀ X ≥ X₀, let N := prefixLength q X
              let L := X / 2 ^ N
              ∃ F, L ≤ b * F ∧ ∀ r, 1 ≤ r → r ≤ 2 ^ N → F ≤ (prefixFailures N r L).card

/-- For each fixed prefix fraction, a positive fraction of residues have
a balanced merger over the specified window length. -/
def MergerAbundance (D : ℕ → ℕ) : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∃ a X₀ : ℕ, 0 < a ∧
    ∀ X ≥ X₀, let N := prefixLength q X
              2 ^ N ≤ a * count (BalancedMerger N (D X)) (2 ^ N)

/-- Derive a lower bound with constants independent of X. The width
may vary with X, including the critical width. -/
theorem many_missed_windows {D : ℕ → ℕ}
    (transfer : UniformPrefixTransfer) (merge : MergerAbundance D)
    (density : PositiveLowerDensity Fails) :
    ∃ c X₀ : ℕ, 0 < c ∧ ∀ X ≥ X₀, X ≤ c * count (Misses (D X)) X := by
  obtain ⟨q, b, U, hq, hb, ht⟩ := transfer density
  obtain ⟨a, V, ha, hm⟩ := merge q hq
  refine ⟨2 * (a * b), max 1 (max U V), by positivity, ?_⟩
  intro X hX
  obtain ⟨h1, h2⟩ := max_le_iff.mp hX
  obtain ⟨hU, hV⟩ := max_le_iff.mp h2
  obtain ⟨F, hF, hall⟩ := ht X hU
  refine prefix_transfer_fraction_floor (prefixLength_bound q h1) ?_ hF
  apply le_trans (hm X hV)
  apply Nat.mul_le_mul_left
  apply Finset.card_le_card
  intro r hr
  obtain ⟨hl, hu, hmr⟩ := mem_anchors.mp hr
  exact mem_transferResidues.mpr ⟨hl, hu, hmr, hall r hl hu⟩

/-- A budgeted certificate upper-bounds the actual number of missed windows. -/
theorem sparse_of_gap_bound {D k : ℕ → ℕ} (hd : ∀ X, 1 ≤ D X)
    (bound : ∀ d N : ℕ, ∃ X ≥ N, d * gapSum (D X) 0 (X + D X)
      (anchors (Budget (k X)) (X + D X - 1)).sort < X) :
    SparseWindows D := by
  intro d N
  obtain ⟨X, hx, hg⟩ := bound d N
  refine ⟨X, hx, ?_⟩
  rw [← count_avoids_eq_gapSum _ _ _ (hd X)] at hg
  refine lt_of_le_of_lt (Nat.mul_le_mul_left d (count_mono ?_)) hg
  exact fun n _ _ hn => (misses_iff_forall_budget _ _).mp hn (k X)

end Collatz
