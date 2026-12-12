import Collatz.DigitSample
import Collatz.Passage

/-!
# Comparing one progression with the whole interval

Split the interval into its ternary residue classes. Each sample
equals its digit projection, so the projection estimate controls
the entire difference from the interval average.
-/

namespace Collatz.Digit

open Finset Collatz.Passage

/-- Averaging the progression samples over a complete set of residues
recovers the ordinary interval average. -/
theorem avg_eq_samples (t g M : ℕ) (f : ℕ → ℝ) :
    avg (3^g*(2^t*M)) (fun n => f (shortcut^[t] n)) =
      (∑ c ∈ range (3^g), sample t g M c f) / 3^g := by
  unfold avg sample
  rw [split_sum, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
    Nat.cast_ofNat, Nat.cast_ofNat, mul_comm ((3:ℝ)^g), div_mul_eq_div_div, sum_div]

/-- For a least nonnegative residue, the full transfer error is
bounded by the sum of digit discrepancies. -/
theorem sample_transfer (t g M b : ℕ) (f : ℕ → ℝ)
    (hf : ∀ n, f n ∈ Set.Icc (0:ℝ) 1) (hb : b < 3^g) :
    |sample t g M b f - avg (3^g*(2^t*M)) (fun n => f (shortcut^[t] n))| ≤
      ∑ j ∈ range g, total t j := by
  have he : (∑ c ∈ range (3^g), sample t g M c f) =
      ∑ c ∈ range (3^g), projection t c (row t g M f) :=
    sum_congr rfl fun c hc => sample_eq_projection t g M c f (mem_range.mp hc)
  rw [avg_eq_samples, he, sample_eq_projection t g M b f hb]
  exact projection_mix t g b (row t g M f) (row_bound t g M f hf) (row_period t g M f)

end Collatz.Digit
