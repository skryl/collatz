import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A block schedule for the pair process

For each fixed multiple of the diffusive scale, a fixed number of blocks
suffices. The width and duration of each block depend on the time horizon.
-/

namespace Collatz.Pair

private theorem schedule_log_le {M L : ℕ} (h : M + 1 ≤ L) :
    Nat.log 2 ((M + 1) * L) ≤ 2 * L := by
  have hL : L ≤ 2 ^ L := Nat.lt_two_pow_self.le
  have hp : (M + 1) * L ≤ 2 ^ (2 * L) := by
    rw [two_mul, pow_add]
    exact Nat.mul_le_mul (h.trans hL) hL
  exact (Nat.log_mono_right hp).trans (Nat.log_pow (by decide) _).le

/-- The blocks cover a total width at least `K √n` while consuming at most
half the horizon. Each duration includes the cost of the translated
valuation sum up to level `(M + 1) L`. -/
theorem exists_schedule (K : ℕ) :
    ∃ M : ℕ, 0 < M ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∃ L t : ℕ, 0 < L ∧ 0 < t ∧ (K : ℝ) * Real.sqrt n ≤ ((M * L : ℕ) : ℝ) ∧
        M * t ≤ n / 2 ∧ 6 * L * (18 * L + 1 + 2 * Nat.log 2 ((M + 1) * L)) ≤ t := by
  let A := 600 * (K + 1)
  let M := 2 * (K + 1) * A
  have hA : 0 < A := by unfold A; positivity
  refine ⟨M, by unfold M; positivity, ((M + 1) * A) ^ 2, ?_⟩
  intro n hn
  let L := n.sqrt / A
  have hML : M + 1 ≤ L := (Nat.le_div_iff_mul_le hA).mpr (Nat.le_sqrt'.mpr hn)
  have hL : 0 < L := by omega
  let t := 6 * L * (18 * L + 1 + 2 * Nat.log 2 ((M + 1) * L))
  refine ⟨L, t, hL, by unfold t; positivity, ?_, ?_, le_rfl⟩
  · have hs : n.sqrt + 1 ≤ (L + 1) * A :=
      (Nat.div_lt_iff_lt_mul hA).mp (Nat.lt_succ_self L)
    have hw : K * (n.sqrt + 1) ≤ M * L := calc
      K * (n.sqrt + 1) ≤ (K + 1) * ((2 * L) * A) :=
        Nat.mul_le_mul (Nat.le_succ K) (hs.trans (Nat.mul_le_mul_right _ (by omega)))
      _ = M * L := by unfold M; ring
    exact (mul_le_mul_of_nonneg_left Real.real_sqrt_le_nat_sqrt_succ
      (Nat.cast_nonneg K)).trans (by exact_mod_cast hw)
  · have hlog := schedule_log_le hML
    have ht : t ≤ 6 * L * (23 * L) := Nat.mul_le_mul_left _ (by omega)
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    calc
      M * t * 2 ≤ M * (6 * L * (23 * L)) * 2 :=
        Nat.mul_le_mul_right 2 (Nat.mul_le_mul_left M ht)
      _ = 331200 * ((K + 1) * L) ^ 2 := by unfold M A; ring
      _ ≤ 360000 * ((K + 1) * L) ^ 2 := Nat.mul_le_mul_right _ (by decide)
      _ = (L * A) ^ 2 := by unfold A; ring
      _ ≤ n := Nat.le_sqrt'.mp (Nat.div_mul_le_self _ _)

/-- A polynomial offset fits in a number of bits whose linear processing
cost fits in the other half of the horizon. -/
theorem exists_offset_bits (K : ℕ) (hK : 0 < K) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∃ B : ℕ, 0 < B ∧ K * B ≤ n / 2 ∧ n ^ 12 ≤ 2 ^ B := by
  refine ⟨(48 * K) ^ 2, ?_⟩
  intro n hn
  have hs : 48 * K ≤ n.sqrt := Nat.le_sqrt'.mpr hn
  refine ⟨24 * n.sqrt, by omega, ?_, ?_⟩
  · apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    calc
      K * (24 * n.sqrt) * 2 = 48 * K * n.sqrt := by ring
      _ ≤ n.sqrt * n.sqrt := Nat.mul_le_mul_right _ hs
      _ ≤ n := Nat.sqrt_le _
  · have hp : n.sqrt + 1 ≤ 2 ^ n.sqrt := Nat.lt_two_pow_self
    calc
      n ^ 12 ≤ ((2 ^ n.sqrt) ^ 2) ^ 12 :=
        Nat.pow_le_pow_left ((Nat.lt_succ_sqrt' n).le.trans (Nat.pow_le_pow_left hp _)) _
      _ = 2 ^ (24 * n.sqrt) := by rw [← pow_mul, ← pow_mul]; ring_nf

end Collatz.Pair
