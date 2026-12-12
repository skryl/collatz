import Collatz.Digit

/-!
# Orthogonality of centered ternary digit tests

On a complete period, split the highest tested digit into its three
values. The lower tests are unchanged and the three values of the
highest test add to zero. Thus adding a test increases the mean
square by at most one. Nonnegativity permits rounding the upper
limit of an incomplete sum up to a whole number of periods.
-/

namespace Collatz.Digit

open Finset

private theorem test_shift {h : ℕ} (ψ : Test h) (z d : ℕ) (hd : 3 ^ (h + 1) ∣ d) :
    ψ.f (z + d) = ψ.f z := by
  obtain ⟨n, rfl⟩ := hd
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, ← Nat.add_assoc, ψ.period, ih]

private theorem lower_shift (p k z d : ℕ) (φ : ∀ j, Test (p + j)) (hd : 3 ^ (p + k) ∣ d) :
    (∑ j ∈ range k, (φ j).f (z + d)) = ∑ j ∈ range k, (φ j).f z := by
  refine sum_congr rfl fun j hj => test_shift (φ j) z d (dvd_trans ?_ hd)
  have := mem_range.mp hj
  exact pow_dvd_pow 3 (by omega)

/-- The mixed term cancels after summing over the three possible digits. -/
private theorem triple_square {h : ℕ} (ψ : Test h) (z : ℕ) (x : ℝ) :
    (x + ψ.f z)^2 + (x + ψ.f (z + 3^h))^2 + (x + ψ.f (z + 2 * 3^h))^2 ≤
      3 * x^2 + 3 := by
  have sq (i : ℕ) : (ψ.f i)^2 ≤ 1 := by
    obtain ⟨hl, hr⟩ := abs_le.mp (ψ.bound i)
    nlinarith
  have hz := congrArg (fun t : ℝ => 2 * x * t) (ψ.center z)
  linarith [sq z, sq (z + 3^h), sq (z + 2 * 3^h)]

private theorem sum_three_blocks (N : ℕ) (f : ℕ → ℝ) :
    (∑ z ∈ range (N * 3), f z) =
      ∑ z ∈ range N, (f z + f (z + N) + f (z + 2 * N)) := by
  rw [show N * 3 = N + N + N by omega, sum_range_add, sum_range_add,
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  rw [Nat.add_comm N z, Nat.add_comm (N + N) z, two_mul]

private theorem test_full_period (p k : ℕ) (φ : ∀ j, Test (p + j)) :
    (∑ z ∈ range (3 ^ (p + k)), (∑ j ∈ range k, (φ j).f z)^2) ≤ (3 : ℝ)^(p+k) * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, pow_succ, sum_three_blocks]
    calc
      _ ≤ ∑ z ∈ range (3 ^ (p + k)), (3 * (∑ j ∈ range k, (φ j).f z)^2 + 3 : ℝ) := by
        refine sum_le_sum fun z _ => ?_
        simp only [sum_range_succ, lower_shift p k z _ φ (dvd_refl _),
          lower_shift p k z _ φ (dvd_mul_left _ 2)]
        exact triple_square (φ k) z _
      _ ≤ _ := by
        have three (x : ℝ) : 3 * x = x + x + x := by linarith
        simp only [three, sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
          Nat.cast_pow, Nat.cast_ofNat, Nat.cast_succ]
        rw [pow_succ]
        linarith

/-- On any initial interval the second moment costs at most one
extra period, uniformly in the choices of tests. -/
theorem test_second_moment (p k M : ℕ) (φ : ∀ j, Test (p + j)) :
    (∑ z ∈ range M, (∑ j ∈ range k, (φ j).f z)^2) ≤ (M + 3^(p+k) : ℝ) * k := by
  let N : ℕ := 3 ^ (p + k)
  have blocks (n : ℕ) :
      (∑ z ∈ range (N * n), (∑ j ∈ range k, (φ j).f z)^2) ≤ ((N * n : ℕ) : ℝ) * k := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ, sum_range_add, Nat.cast_add, add_mul]
      apply add_le_add ih
      have shift (z : ℕ) :
          (∑ j ∈ range k, (φ j).f (N * n + z)) = ∑ j ∈ range k, (φ j).f z := by
        rw [Nat.add_comm]
        exact lower_shift p k z _ φ (dvd_mul_right N n)
      simp only [shift]
      simpa only [N, Nat.cast_pow, Nat.cast_ofNat] using test_full_period p k φ
  have hN : 0 < N := by unfold N; positivity
  have hdiv := Nat.mod_add_div M N
  have hrem := Nat.mod_lt M hN
  have hpad : M ≤ N * (M / N + 1) := by rw [Nat.mul_succ]; omega
  have hup : N * (M / N + 1) ≤ M + N := by rw [Nat.mul_succ]; omega
  apply le_trans (sum_le_sum_of_subset_of_nonneg (range_mono hpad) (fun _ _ _ => sq_nonneg _))
  apply le_trans (blocks _)
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg k)
  simpa only [Nat.cast_add, N, Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr hup

end Collatz.Digit
