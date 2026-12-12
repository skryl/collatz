import Collatz.MeanEndpoint
import Collatz.MeanPeriod
import Collatz.MeanSchedule

/-!
# A recurrence for prefix averages

The exponent four leaves a strict margin for the discrete maximum
principle on binary ranks.
-/

namespace Collatz.Mean

open Collatz.Passage Finset

private theorem comparison (B N M t : ℕ) (hM : 0 < M) (hl : 2^t*M ≤ N/2)
    (hu : N/2 < 2^t*(M+1)) (f : ℕ → ℝ) (hf : Label B f) :
    |avg N f - (avg (N/2) f + avg (3*(N/2)) f)/2| ≤
      Digit.total t 0 + (3*(B:ℝ)+10)/M := by
  have h₁ := endpoint_block hf hM (by positivity : 0 < 2*2^t)
    (show 2*2^t*M ≤ N by rw [mul_assoc]; omega)
    (show N < 2*2^t*(M+1) by rw [mul_assoc]; omega)
  have h₂ := endpoint_block hf hM (Nat.two_pow_pos _) hl hu
  have h₃ := endpoint_block hf hM (by positivity : 0 < 3*2^t)
    (show 3*2^t*M ≤ 3*(N/2) by rw [mul_assoc]; omega)
    (show 3*(N/2) < 3*2^t*(M+1) by rw [mul_assoc]; omega)
  have h₀ := period B t M f hf
  rw [Nat.mul_assoc 2] at h₁
  rw [Nat.mul_assoc 3] at h₃
  simp only [abs_le, add_div] at h₀ h₁ h₂ h₃ ⊢
  rw [show (10:ℝ)/M = 10*(1/M) by ring]
  have hp : (0:ℝ) ≤ 1/M := by positivity
  constructor <;> linarith only [h₀.1, h₀.2, h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2, hp]

/-- The recurrence is uniform in every label with a given threshold. -/
theorem harmonic (B : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ f : ℕ → ℝ, Label B f →
    |avg N f - (avg (N/2) f + avg (3*(N/2)) f)/2| ≤ 1 / (N.log2:ℝ)^4 := by
  obtain ⟨N₀,h⟩ := schedule B
  refine ⟨N₀,?_⟩
  intro N hN f hf
  obtain ⟨t,M,hM,hl,hu,he⟩ := h N hN
  exact (comparison B N M t hM hl hu f hf).trans he

end Collatz.Mean
