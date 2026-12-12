import Collatz.Parity
import Collatz.Counts

/-!
# Transfer from balanced prefixes to missed windows

Use representatives 1 through 2^N, with 2^N representing the zero class.
The starts r + 2^N k, for 0 ≤ k < L, then partition the positive integers
through 2^N L. Each failing endpoint in a balanced class produces a missed
window at its corresponding start. The window may extend beyond the sample.

All estimates are integral. A factor a in a bound M ≤ a C expresses a
lower proportion of 1/a when a is positive.
-/

namespace Collatz

open Finset
open scoped Classical

/-- Failing indices among the first L terms of the progression with initial
term the endpoint at r and common difference 3 raised to its odd count. -/
noncomputable def prefixFailures (N r L : ℕ) : Finset ℕ :=
  (range L).filter fun k => Fails (shortcut^[N] r + 3 ^ oddInputs N r * k)

@[simp] theorem mem_prefixFailures {N r L k : ℕ} :
    k ∈ prefixFailures N r L ↔
      k < L ∧ Fails (shortcut^[N] r + 3 ^ oddInputs N r * k) := by
  simp [prefixFailures]

/-- The corresponding start fails exactly when its endpoint fails. -/
theorem mem_prefixFailures_iff_start (N r L k : ℕ) :
    k ∈ prefixFailures N r L ↔ k < L ∧ Fails (r + 2 ^ N * k) := by
  rw [mem_prefixFailures, ← shortcut_lift, fails_shortcut_iterate]

theorem BalancedMerger.misses_of_mem_prefixFailures {N D r L k : ℕ}
    (h : BalancedMerger N D r) (hk : k ∈ prefixFailures N r L) :
    Misses D (r + 2 ^ N * k) := by
  have hm := (balancedMerger_lift_iff N D r k).mpr h
  intro i hi
  exact (hm.fails_iff hi).mpr ((mem_prefixFailures_iff_start N r L k).mp hk).2

private theorem prefix_start_le {m r k L : ℕ} (hr : r ≤ m) (hk : k < L) :
    r + m * k ≤ m * L := by
  have h := Nat.mul_le_mul_left m hk
  rw [Nat.mul_succ] at h
  omega

private theorem prefix_start_injective {m r s k j : ℕ}
    (hr : 1 ≤ r) (hr' : r ≤ m) (hs : 1 ≤ s) (hs' : s ≤ m)
    (he : r + m * k = s + m * j) : r = s ∧ k = j := by
  have he' : k = j := by
    rcases lt_trichotomy k j with h | h | h
    · have := prefix_start_le hr' h
      omega
    · exact h
    · have := prefix_start_le hs' h
      omega
  subst j
  exact ⟨Nat.add_right_cancel he, rfl⟩

/-- Sum the actual failing counts over any chosen set of balanced classes.
Distinct pairs (r,k) give distinct starts, even when the windows overlap. -/
theorem sum_prefixFailures_le_count_misses {N D L X : ℕ} {R : Finset ℕ}
    (hR : ∀ r ∈ R, 1 ≤ r ∧ r ≤ 2 ^ N ∧ BalancedMerger N D r)
    (hX : 2 ^ N * L ≤ X) :
    ∑ r ∈ R, (prefixFailures N r L).card ≤ count (Misses D) X := by
  rw [← card_sigma]
  apply card_le_card_of_injOn (fun x : (r : ℕ) × ℕ => x.1 + 2 ^ N * x.2)
  · rintro ⟨r, k⟩ hx
    obtain ⟨hr, hk⟩ := mem_sigma.mp hx
    obtain ⟨hr₁, hr₂, hm⟩ := hR r hr
    apply mem_anchors.mpr
    exact ⟨hr₁.trans (Nat.le_add_right _ _),
      (prefix_start_le hr₂ (mem_prefixFailures.mp hk).1).trans hX,
      hm.misses_of_mem_prefixFailures hk⟩
  · rintro ⟨r, k⟩ hx ⟨s, j⟩ hy he
    obtain ⟨hr₁, hr₂, _⟩ := hR r (mem_sigma.mp hx).1
    obtain ⟨hs₁, hs₂, _⟩ := hR s (mem_sigma.mp hy).1
    obtain ⟨rfl, rfl⟩ := prefix_start_injective hr₁ hr₂ hs₁ hs₂ he
    rfl

/-- Representatives that merge at time N and have at least F failures
in the length L progression of endpoints. -/
noncomputable def transferResidues (N D L F : ℕ) : Finset ℕ :=
  anchors (fun r => BalancedMerger N D r ∧ F ≤ (prefixFailures N r L).card) (2 ^ N)

@[simp] theorem mem_transferResidues {N D L F r : ℕ} :
    r ∈ transferResidues N D L F ↔
      1 ≤ r ∧ r ≤ 2 ^ N ∧ BalancedMerger N D r ∧ F ≤ (prefixFailures N r L).card := by
  simp [transferResidues]

/-- At least B qualifying classes with F failures each yield B F distinct
missed windows, for every sample containing the L complete periods. -/
theorem prefix_transfer_le {N D L B F X : ℕ}
    (hB : B ≤ (transferResidues N D L F).card) (hX : 2 ^ N * L ≤ X) :
    B * F ≤ count (Misses D) X := by
  let R := transferResidues N D L F
  calc
    B * F ≤ R.card * F := Nat.mul_le_mul_right F hB
    _ = ∑ _r ∈ R, F := by simp
    _ ≤ ∑ r ∈ R, (prefixFailures N r L).card :=
      sum_le_sum fun _ hr => (mem_transferResidues.mp hr).2.2.2
    _ ≤ count (Misses D) X := by
      apply sum_prefixFailures_le_count_misses _ hX
      intro r hr
      obtain ⟨h₁, h₂, hm, _⟩ := mem_transferResidues.mp hr
      exact ⟨h₁, h₂, hm⟩

theorem prefix_transfer {N D L B F : ℕ}
    (hB : B ≤ (transferResidues N D L F).card) :
    B * F ≤ count (Misses D) (2 ^ N * L) :=
  prefix_transfer_le hB le_rfl

/-- Multiply the two lower proportions on a sample of complete periods. -/
theorem prefix_transfer_fraction {N D L F a b : ℕ}
    (ha : 2 ^ N ≤ a * (transferResidues N D L F).card) (hb : L ≤ b * F) :
    2 ^ N * L ≤ a * b * count (Misses D) (2 ^ N * L) := by
  calc
    2 ^ N * L ≤ a * (transferResidues N D L F).card * (b * F) :=
      Nat.mul_le_mul ha hb
    _ = a * b * ((transferResidues N D L F).card * F) := by ac_rfl
    _ ≤ a * b * count (Misses D) (2 ^ N * L) :=
      Nat.mul_le_mul_left _ (prefix_transfer le_rfl)

/-- For arbitrary X, take all complete periods. At most a factor of two
is lost, provided that the sample contains at least one full period. -/
theorem prefix_transfer_fraction_floor {N D F a b X : ℕ} (hN : 2 ^ N ≤ X)
    (ha : 2 ^ N ≤ a * (transferResidues N D (X / 2 ^ N) F).card)
    (hb : X / 2 ^ N ≤ b * F) :
    X ≤ 2 * (a * b) * count (Misses D) X := by
  have hX := Nat.mul_div_le X (2 ^ N)
  have h₁ : 1 ≤ X / 2 ^ N := (Nat.le_div_iff_mul_le (Nat.two_pow_pos N)).mpr (by simpa)
  have h₂ := Nat.mul_le_mul_left (2 ^ N) h₁
  have h₃ := Nat.lt_mul_div_succ X (Nat.two_pow_pos N)
  rw [Nat.mul_succ] at h₃
  let R := transferResidues N D (X / 2 ^ N) F
  calc
    X ≤ 2 * (2 ^ N * (X / 2 ^ N)) := by omega
    _ ≤ 2 * (a * R.card * (b * F)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul ha hb)
    _ = 2 * (a * b) * (R.card * F) := by ac_rfl
    _ ≤ 2 * (a * b) * count (Misses D) X :=
      Nat.mul_le_mul_left _ (prefix_transfer_le le_rfl hX)

/-- Uniform positive fractions at every sufficiently large sample size
imply positive lower density. Both the common clock N and threshold F
may depend on the sample size. -/
theorem positiveLowerDensity_of_prefix_transfer {D a b X₀ : ℕ}
    (ha : 0 < a) (hb : 0 < b)
    (h : ∀ X ≥ X₀, ∃ N F : ℕ, 2 ^ N ≤ X ∧
      2 ^ N ≤ a * (transferResidues N D (X / 2 ^ N) F).card ∧
      X / 2 ^ N ≤ b * F) :
    PositiveLowerDensity (Misses D) := by
  refine ⟨2 * (a * b), X₀, by positivity, ?_⟩
  intro X hX
  obtain ⟨N, F, hN, h₁, h₂⟩ := h X hX
  exact prefix_transfer_fraction_floor hN h₁ h₂

end Collatz
