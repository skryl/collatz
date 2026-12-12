import Collatz.BlockCompression

/-!
# Reducing a polynomial class count by successive segments

The arithmetic below uses a single estimate for an additional 64 t
steps and then n comparison steps. Taking n = 63 t multiplies the
elapsed time by 128. Each such segment saves one power of m until
the expected class count is bounded by a constant times m squared.
-/

namespace Collatz.Block

private def stageTime (m i : ℕ) : ℕ := 128 ^ i * (64 * m ^ 2)

private theorem next_time (m i : ℕ) :
    stageTime m (i + 1) = 65 * stageTime m i + 63 * stageTime m i := by
  unfold stageTime
  rw [pow_succ]
  ring

private theorem stage_lower (m i : ℕ) : m ^ 2 ≤ stageTime m i := by
  unfold stageTime
  have h : 1 ≤ (128 : ℕ) ^ i := one_le_pow₀ (by decide)
  calc
    m ^ 2 ≤ 64 * m ^ 2 := by omega
    _ ≤ _ := Nat.le_mul_of_pos_left _ h

private theorem stage_upper (m i : ℕ) :
    (stageTime m i : ℝ) = 128 ^ i * 64 * (m : ℝ) ^ 2 := by
  simp [stageTime, mul_assoc]

/-- Hypothesis on the expected class count for one fresh segment. -/
def StageEstimate : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ m : ℕ, 0 < m → ∀ D : ℕ, D ≤ 2 ^ (m ^ 2) →
    ∀ t : ℕ, m ^ 2 ≤ t → ∀ n : ℕ, 0 < n →
      Real.sqrt n * (fair advance (65 * t + n) size (initial D 1) - 1) ≤
        A * (t + fair advance t size (initial D 1))

private def StageSize (i j : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 0 < m → ∀ D : ℕ, D ≤ 2 ^ (m ^ 2) →
    fair advance (stageTime m i) size (initial D 1) ≤ C * (m : ℝ) ^ j

private theorem stage_step (h : StageEstimate) {i j : ℕ} (hj : 1 ≤ j)
    (ih : StageSize i (j + 1)) : StageSize (i + 1) j := by
  obtain ⟨A, hA, hs⟩ := h
  obtain ⟨C, hC, he⟩ := ih
  let L := (128 : ℝ) ^ i * 64
  have hL : 0 < L := by unfold L; positivity
  refine ⟨1 + A * (L + C), by positivity, ?_⟩
  intro m hm D hD
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have htt := stage_lower m i
  have ht : 0 < stageTime m i := lt_of_lt_of_le (by positivity) htt
  have htime : (stageTime m i : ℝ) ≤ L * (m : ℝ)^(j+1) := by
    rw [stage_upper]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm' (by omega)) hL.le
  have hsq : (m : ℝ) ≤ Real.sqrt (↑(63 * stageTime m i : ℕ)) := by
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast (show m ^ 2 ≤ 63 * stageTime m i by omega)
  have hbig := (hs m hm D hD _ htt (63 * stageTime m i) (by positivity)).trans
    (mul_le_mul_of_nonneg_left (add_le_add htime (he m hm D hD)) hA.le)
  rw [next_time]
  have hmp : 0 < (m : ℝ) := by positivity
  have hpow : 1 ≤ (m : ℝ) ^ j := one_le_pow₀ hm'
  have hx : A * (L * (m : ℝ) ^ (j + 1) + C * (m : ℝ) ^ (j + 1)) ≤
      Real.sqrt (↑(63 * stageTime m i : ℕ)) * (A * (L + C) * (m : ℝ) ^ j) := by
    rw [pow_succ]
    apply le_trans _ (mul_le_mul_of_nonneg_right hsq
      (show 0 ≤ A * (L + C) * (m : ℝ) ^ j by positivity))
    exact le_of_eq (by ring)
  have hfinal := le_of_mul_le_mul_left (hbig.trans hx) (hmp.trans_le hsq)
  linarith only [hfinal, hpow]

/-- Four segments suffice to lower the exponent from six to two. -/
theorem four_stages (h : StageEstimate) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 0 < m → ∀ D : ℕ, D ≤ 2 ^ (m ^ 2) →
      fair advance (128 ^ 4 * (64 * m ^ 2)) size (initial D 1) ≤ C * (m : ℝ) ^ 2 := by
  have h0 : StageSize 0 6 := by simpa [StageSize, stageTime] using first_compression
  have h1 : StageSize 1 5 := stage_step h (by decide) h0
  have h2 : StageSize 2 4 := stage_step h (by decide) h1
  have h3 : StageSize 3 3 := stage_step h (by decide) h2
  exact stage_step h (i := 3) (j := 2) (by decide) h3

end Collatz.Block
