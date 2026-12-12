import Collatz.AdditiveGeometric
import Collatz.AdditiveEnergy

/-!
# Finding a dilation with small Fourier coefficient
-/

namespace Collatz.Additive

open Finset

/-- If the original frequency is sufficiently far from one at scale M,
the separated dilates cannot all have large correlations. -/
theorem find_small (S : Finset ℕ) {Q M : ℕ} (hQ : ∀ i ∈ S, i ≤ Q)
    (hM : 0 < M) (F : ℕ → ℂ) (hf : ∀ n, ‖F n‖ ≤ 1) {δ : ℝ} (hd : 0 < δ)
    (hk : 2 < (S.card:ℝ) * δ^2) {z : ℂ} (hz : ‖z‖ = 1)
    (hu : (Q:ℝ)*‖1-z‖ ≤ 1/2) (hl : 4*(S.card:ℝ) ≤ M*‖1-z‖) :
    ∃ q ∈ S, ‖∑ n ∈ range M, F n * (z^q)^n‖ ≤ δ*M := by
  have hk' : 0 < (S.card:ℝ) := by
    by_contra! hn
    have := mul_nonpos_of_nonpos_of_nonneg hn (sq_nonneg δ)
    linarith
  have hz' : 0 < ‖1-z‖ := pos_of_mul_pos_right
    (lt_of_lt_of_le (by positivity) hl) (Nat.cast_nonneg _)
  have ho (i : ℕ) (hi : i ∈ S) (j : ℕ) (hj : j ∈ S) (hne : i ≠ j) :
      ‖∑ n ∈ range M, (z^i)^n * star ((z^j)^n)‖ ≤ (M:ℝ)/S.card := by
    apply (le_div_iff₀ hk').mpr
    apply le_of_mul_le_mul_right _ hz'
    rw [mul_right_comm]
    exact (mul_le_mul_of_nonneg_right (cross hz (hQ i hi) (hQ j hj) hne hu M) hk'.le).trans hl
  have he := energy S M z hz F hf _ (by positivity) ho
  rw [mul_div_cancel₀ _ hk'.ne'] at he
  by_contra! h
  have ht : (S.card:ℝ)*(δ*M)^2 ≤ (M:ℝ)*(M+M) := by
    calc
      _ = ∑ _ ∈ S, (δ*M)^2 := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := (sum_le_sum fun i hi =>
        pow_le_pow_left₀ (by positivity) (h i hi).le 2).trans he
  have h' := mul_lt_mul_of_pos_right hk (show 0 < (M:ℝ)^2 by positivity)
  linarith only [ht,h']

theorem rank_bounds {N Q : ℕ} (hQ : 0 < Q) (hn : Q ≤ N) :
    0 < N/Q ∧ N ≤ 2 * Q * (N/Q) := by
  have ht : 0 < N/Q := (Nat.le_div_iff_mul_le hQ).2 (by simpa using hn)
  refine ⟨ht,?_⟩
  have hm := Nat.mod_lt N hQ
  have hd := Nat.div_add_mod N Q
  have hp : Q ≤ Q*(N/Q) := Nat.le_mul_of_pos_right _ ht
  rw [mul_assoc]
  omega

/-- With M complete blocks of length Q, the same cutoff suffices
for every dilation in the finite set. -/
theorem scaled_distance {N Q : ℕ} (hQ : 0 < Q) (hn : Q ≤ N)
    (k : ℕ) (z : ℂ) (h : 8*(Q:ℝ)*k ≤ N*‖1-z‖) :
    4*(k:ℝ) ≤ (↑(N/Q):ℝ)*‖1-z‖ := by
  have ht : (N:ℝ) ≤ 2*Q*(↑(N/Q):ℝ) := by exact_mod_cast (rank_bounds hQ hn).2
  apply le_of_mul_le_mul_left _ (show 0 < 2*(Q:ℝ) by positivity)
  calc
    _ = 8*(Q:ℝ)*k := by ring
    _ ≤ _ := h
    _ ≤ 2*Q*(↑(N/Q):ℝ)*‖1-z‖ := mul_le_mul_of_nonneg_right ht (norm_nonneg _)
    _ = _ := mul_assoc _ _ _

end Collatz.Additive
