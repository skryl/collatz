import Collatz.PowerBand

/-!
# A quadratic lower bound for the missed fraction on arbitrary power lists
-/

namespace Collatz.PowerList

open Finset Function Filter Topology Carry Carry.Forced Deadline
open scoped Classical

/-- Number of width bits in the interval used to compare the two samples. -/
noncomputable def widthBits (J h : ℕ) := extra J + h + 3

/-- The same constants Q and R as in the interval estimate. The denominator
L can be increased to L + widthBits J h - 1 before the final rounding. -/
def ListLower (Q R : ℕ) : Prop :=
  ¬Conjecture → ∃ d L₀ : ℕ, 0 < d ∧ ∀ L ≥ L₀, ∀ J h : ℕ, Q * widthBits J h ≤ L →
    ∀ s, Admissible J (2^h) s → ∀ k : ℕ,
      2^L ≤ d * 2^(R * (1 + (widthBits J h)^2/L)) * failures k s (2^L)

theorem list_lower {Q R : ℕ}
    (h : ¬Conjecture → ∃ d X₀ : ℕ, 0 < d ∧ ∀ X ≥ X₀, ∀ w : ℕ, Q * w ≤ X.log2 →
      X ≤ d * 2 ^ (R * (1 + w ^ 2 / X.log2)) * count (Misses (2 ^ w)) X) :
    ListLower Q R := by
  intro hf
  obtain ⟨d,X₀,hd,ht⟩ := h hf
  refine ⟨d,X₀+1,hd,?_⟩
  intro L hL J u hw s hs k
  let D := 2^u * span (extra J)
  let X := 2^L*D
  have hD : 0 < D := by unfold D span; positivity
  have hx : 2^L ≤ X := Nat.le_mul_of_pos_right _ hD
  have hx₁ : X₀ ≤ X :=
    ((show X₀ ≤ L by omega).trans Nat.lt_two_pow_self.le).trans hx
  have hh : L ≤ X.log2 :=
    (Nat.le_log2 (by unfold X; positivity : X ≠ 0)).mpr hx
  have hp : 2^widthBits J u = 2*D := by
    rw [widthBits,pow_add,pow_add]
    unfold D span
    ring
  have h₀ := ht X hx₁ (widthBits J u) (hw.trans hh)
  rw [hp] at h₀
  have hc : R * (1 + widthBits J u ^ 2 / X.log2) ≤ R * (1 + widthBits J u ^ 2 / L) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_left
      (Nat.div_le_div_left hh (by omega : 0 < L)) _)
  apply le_of_mul_le_mul_right _ hD
  rw [mul_assoc _ (failures _ _ _)]
  exact h₀.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
    (by decide) hc)) (hs.transfer (Nat.two_pow_pos _) le_rfl k _))

theorem list_constants : ∃ Q R : ℕ, 0 < Q ∧ 0 < R ∧ ListLower Q R := by
  obtain ⟨Q,R,hQ,hR,h⟩ := dyadic_miss_lower
  exact ⟨Q,R,hQ,hR,list_lower h⟩

/-- There is a common ordinary deadline for any finite collection of
positive probes, regardless of their size or how the lists are chosen. -/
theorem failures_zero (hc : Conjecture) (s : ℕ → List ℕ) (M : ℕ)
    (hs : ∀ b, 1 ≤ b → ∃ y ∈ s b, 0 < y) : ∃ k, failures k s M = 0 := by
  let Y := (range (M+1)).sup fun b => (s b).toFinset.sup id
  obtain ⟨k,hk⟩ := finite_cap Y 1
  refine ⟨k,?_⟩
  rw [failures_eq,count,card_eq_zero]
  apply eq_empty_iff_forall_notMem.mpr
  intro b hb
  obtain ⟨ha,hb,h⟩ := mem_anchors.mp hb
  obtain ⟨y,hy,hp⟩ := hs b ha
  have hu : y ≤ Y :=
    (le_sup (f := id) (List.mem_toFinset.mpr hy)).trans
      (le_sup (f := fun b => (s b).toFinset.sup id) (mem_range.mpr (Nat.lt_succ_of_le hb)))
  exact h _ hy (hk y hu 1 le_rfl (hc y hp))

/-- A nonempty admissible choice has a positive probe at each anchor. -/
theorem Admissible.pos {s : ℕ → List ℕ} {H J : ℕ} (hs : Admissible J H s)
    (hne : ∀ b, 1 ≤ b → s b ≠ []) (b : ℕ) (hb : 1 ≤ b) :
    ∃ y ∈ s b, 0 < y := by
  obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil _ (hne b hb)
  obtain ⟨j,_,hj⟩ := mem_bands.mp (hs b hb _ hy)
  exact ⟨y,hy,hj.pos⟩

/-- An exact finite bound at any fixed width. -/
theorem ListLower.exponent {Q R : ℕ} (hl : ListLower Q R) (hf : ¬Conjecture) :
    ∃ d L₀ : ℕ, ∀ L ≥ L₀, ∀ J h : ℕ, Q*widthBits J h ≤ L →
      ∀ p, d + R * (1 + (widthBits J h)^2/L) ≤ p →
      ∀ s, Admissible J (2^h) s → ∀ k : ℕ, 2^L ≤ 2^p * failures k s (2^L) := by
  obtain ⟨d,N,_,hd⟩ := hl hf
  refine ⟨d,N,?_⟩
  intro L hL J h hw p hp s hs k
  apply (hd L hL J h hw s hs k).trans
  apply Nat.mul_le_mul_right
  apply (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := d)).le).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) hp

end Collatz.PowerList
