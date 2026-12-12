import Collatz.DigitTransfer

/-!
# Joint transfer of the odd count and endpoint

The odd count is constant in each binary residue class. The observable
on a row can therefore depend on that count with no extra discrepancy.
-/

namespace Collatz.Clock

open Finset Collatz.Digit

noncomputable def indexedSample (t g M b : ℕ) (f : ℕ → ℕ → ℝ) : ℝ :=
  Passage.avg (2^t*M) (fun i => f (oddInputs t (b+3^g*i)) (shortcut^[t] (b+3^g*i)))

/-- Each binary row uses the observable indexed by its own odd count. -/
theorem indexed_eq_projection (t g M b : ℕ) (f : ℕ → ℕ → ℝ) (hb : b < 3^g) :
    indexedSample t g M b f = projection t b (fun p => row t g M (f p) p) := by
  let H (p z : ℕ) := row t g M (f p) p (z + 3^p*b)
  change indexedSample t g M b f = (∑ w ∈ range (2^t), H (ones t w) (num t w)) / 2^t
  rw [← reindex t g b H, indexedSample, Passage.avg, split_sum, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat, mul_comm ((2:ℝ)^t), div_mul_eq_div_div, sum_div]
  congr 1
  apply sum_congr rfl
  intro u hu
  have ho (z : ℕ) : oddInputs t (b+3^g*(u+2^t*z)) = oddInputs t (b+3^g*u) := by
    rw [show b+3^g*(u+2^t*z) = b+3^g*u+2^t*(3^g*z) by ring, oddInputs_lift]
  simp only [ho]
  exact sample_row t g M b u (f (oddInputs t (b+3^g*u))) hb (mem_range.mp hu)

/-- Combining the progressions gives the ordinary joint average. -/
theorem avg_eq_indexedSamples (t g M : ℕ) (f : ℕ → ℕ → ℝ) :
    Passage.avg (3^g*(2^t*M)) (fun n => f (oddInputs t n) (shortcut^[t] n)) =
      (∑ c ∈ range (3^g), indexedSample t g M c f) / 3^g := by
  unfold indexedSample Passage.avg
  rw [split_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    mul_comm ((3:ℝ)^g), div_mul_eq_div_div, sum_div]

/-- The digit discrepancy controls every test of both count and endpoint,
uniformly in the number of complete periods, including zero periods. -/
theorem indexed_transfer (t g M b : ℕ) (f : ℕ → ℕ → ℝ)
    (hf : ∀ p n, f p n ∈ Set.Icc (0:ℝ) 1) (hb : b < 3^g) :
    |indexedSample t g M b f -
      Passage.avg (3^g*(2^t*M)) (fun n => f (oddInputs t n) (shortcut^[t] n))| ≤
      ∑ j ∈ range g, Digit.total t j := by
  let H (p : ℕ) := row t g M (f p) p
  have he : (∑ c ∈ range (3^g), indexedSample t g M c f) =
      ∑ c ∈ range (3^g), projection t c H :=
    sum_congr rfl fun c hc => indexed_eq_projection t g M c f (mem_range.mp hc)
  rw [avg_eq_indexedSamples, he, indexed_eq_projection t g M b f hb]
  exact projection_mix t g b H
    (fun p => row_bound t g M (f p) (hf p) p) (fun p => row_period t g M (f p) p)

end Collatz.Clock
