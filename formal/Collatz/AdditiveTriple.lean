import Mathlib.RingTheory.RootsOfUnity.Complex

/-! # A pointwise estimate for triple convolution from uniform Fourier cancellation -/

namespace Collatz.Additive

open Finset ComplexConjugate

noncomputable section

/-- Sum of the three weights over the representations of `t` in the box. -/
def triple (N t : ℕ) (f g h : ℕ → ℂ) : ℂ :=
  ∑ i ∈ range N, ∑ j ∈ range N, ∑ k ∈ range N,
    if i + j + k = t then f i * g j * h k else 0

private def poly (N : ℕ) (f : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑ n ∈ range N, f n * z^n

/-- Orthogonality in one full period of a primitive root of unity. -/
theorem orthog {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ M)
    {i j : ℕ} (hi : i < M) (hj : j < M) :
    (∑ l ∈ range M, (ζ^l)^i * conj ((ζ^l)^j)) = if i = j then (M : ℂ) else 0 := by
  have hz : ‖ζ‖ = 1 := hζ.norm'_eq_one (by omega)
  have hone : ζ^j * conj (ζ^j) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, hz]
    simp
  have hr : (∑ l ∈ range M, (ζ^l)^i * conj ((ζ^l)^j)) =
      ∑ l ∈ range M, (ζ^i * conj (ζ^j))^l := by
    refine sum_congr rfl fun l _ => ?_
    rw [pow_right_comm ζ l i, pow_right_comm ζ l j, map_pow, mul_pow]
  rw [hr]
  split
  · next h => subst i; simp only [hone]; simp
  · next h =>
    have hn : ζ^i * conj (ζ^j) ≠ 1 := by
      intro he
      apply h
      apply hζ.pow_inj hi hj
      calc
        ζ^i = ζ^i * (ζ^j * conj (ζ^j)) := by rw [hone, mul_one]
        _ = ζ^i * conj (ζ^j) * ζ^j := by ring
        _ = ζ^j := by rw [he, one_mul]
    rw [geom_sum_eq hn, mul_pow, pow_right_comm ζ i M, ← map_pow,
      pow_right_comm ζ j M, hζ.pow_eq_one]
    simp

/-- Parseval identity for an arbitrary padded sequence of length at most the period. -/
theorem parseval (N : ℕ) (f : ℕ → ℂ) {M : ℕ} {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ M) (hn : N ≤ M) :
    (∑ l ∈ range M, ‖∑ i ∈ range N, f i * (ζ^l)^i‖^2) = (M:ℝ) * ∑ n ∈ range N, ‖f n‖^2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum]
  simp_rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  simp only [map_sum, map_mul, sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  have is : i < N := mem_range.mp hi
  calc
    _ = ∑ j ∈ range N, (f i * conj (f j)) * (if i = j then (M:ℂ) else 0) := by
      refine sum_congr rfl fun j hj => ?_
      rw [← orthog hζ (is.trans_le hn) ((mem_range.mp hj).trans_le hn), mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by simp [hi, mul_comm]

private theorem representation (N t : ℕ) (f g h : ℕ → ℂ) {M : ℕ} {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ M) (hm : 3 * N + t < M) :
    (M:ℂ) * triple N t f g h =
      ∑ l ∈ range M, poly N f (ζ^l) * poly N g (ζ^l) * poly N h (ζ^l) *
        conj ((ζ^l)^t) := by
  have hex (z : ℂ) :
      poly N f z * poly N g z * poly N h z * conj (z^t) =
        ∑ i ∈ range N, ∑ j ∈ range N, ∑ k ∈ range N,
          f i * z^i * (g j * z^j) * (h k * z^k) * conj (z^t) := by
    unfold poly
    rw [sum_mul, sum_mul, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum (a := f i * z^i), sum_mul, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum, sum_mul]
  simp only [triple, hex, mul_sum]
  rw [sum_comm (s := range M)]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm (s := range M)]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_comm (s := range M)]
  refine sum_congr rfl fun k hk => ?_
  simp only [mem_range] at hi hj hk
  have hs : i+j+k < M := by omega
  have ht : t < M := by omega
  calc
    _ = (f i * g j * h k) * (if i+j+k = t then (M:ℂ) else 0) := by
      split <;> ring
    _ = _ := by
      rw [← orthog hζ hs ht, mul_sum]
      refine sum_congr rfl fun l _ => ?_
      rw [pow_add, pow_add]
      ring

private theorem pl_le (N : ℕ) (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1)
    {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ M) (hn : N ≤ M) :
    (∑ l ∈ range M, ‖poly N f (ζ^l)‖^2) ≤ (M:ℝ) * N := by
  unfold poly
  rw [parseval N f hζ hn]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ _ ∈ range N, (1:ℝ)^2 :=
      sum_le_sum fun n _ => pow_le_pow_left₀ (norm_nonneg _) (hf n) _
    _ = _ := by simp

/-- Uniform cancellation of one factor bounds each coefficient of a triple convolution. -/
theorem triple_bound {N : ℕ} (hN : 1 ≤ N) (t : ℕ) (f g h : ℕ → ℂ)
    (hg : ∀ n, ‖g n‖ ≤ 1) (hh : ∀ n, ‖h n‖ ≤ 1) {ε : ℝ} (he : 0 ≤ ε)
    (hf : ∀ z : ℂ, ‖z‖ = 1 → ‖∑ n ∈ range N, f n * z^n‖ ≤ ε*N) :
    ‖triple N t f g h‖ ≤ ε * N^2 := by
  let M := 3*N+t+1
  have hm : 3*N+t < M := Nat.lt_succ_self _
  have hn : N ≤ M := by omega
  have hp : 0 < M := lt_of_lt_of_le hN hn
  let ζ := Complex.exp (2 * Real.pi * Complex.I / M)
  have hζ : IsPrimitiveRoot ζ M := Complex.isPrimitiveRoot_exp M hp.ne'
  have hu (l : ℕ) : ‖ζ^l‖ = 1 := by rw [norm_pow, hζ.norm'_eq_one hp.ne', one_pow]
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hp : (0:ℝ) < M)
  rw [← Complex.norm_natCast M, ← norm_mul, representation N t f g h hζ hm,
    Complex.norm_natCast]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ l ∈ range M, ε*N/2 *
        (‖poly N g (ζ^l)‖^2 + ‖poly N h (ζ^l)‖^2) := by
      refine sum_le_sum fun l _ => ?_
      rw [norm_mul, Complex.norm_conj, norm_pow, hu, one_pow, mul_one, norm_mul,
        norm_mul, mul_assoc]
      refine (mul_le_mul_of_nonneg_right (hf _ (hu l)) (by positivity)).trans ?_
      rw [div_mul_eq_mul_div, mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith [sq_nonneg (‖poly N g (ζ^l)‖ - ‖poly N h (ζ^l)‖)]
    _ ≤ ε*N/2 * (M*N + M*N : ℝ) := by
      rw [← mul_sum, sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (add_le_add (pl_le N g hg hζ hn) (pl_le N h hh hζ hn))
        (by positivity)
    _ = _ := by ring

end
end Collatz.Additive
