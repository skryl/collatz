import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Separation of powers of a unit complex number near one
-/

namespace Collatz.Additive

open Finset

private theorem upper {z : ℂ} (hz : ‖z‖ = 1) (k : ℕ) :
    ‖1-z^k‖ ≤ k * ‖1-z‖ := by
  rw [← geom_sum_mul_neg, norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply (norm_sum_le _ _).trans
  simp [norm_pow,hz]

private theorem lower {z : ℂ} (hz : ‖z‖ = 1) {d Q : ℕ} (hd : 0 < d) (hq : d ≤ Q)
    (h : (Q:ℝ) * ‖1-z‖ ≤ 1/2) :
    ‖1-z‖ ≤ 2 * ‖1-z^d‖ := by
  let s := ∑ i ∈ range d, z^i
  have hu : ‖(d:ℂ)-s‖ ≤ d * (1/2:ℝ) := by
    have hsum : (d:ℂ)-s = ∑ i ∈ range d, (1-z^i) := by
      rw [sum_sub_distrib]
      simp [s]
    rw [hsum]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _i ∈ range d, (1/2:ℝ) := by
        apply sum_le_sum
        intro i hi
        apply (upper hz i).trans
        exact (mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr ((mem_range.mp hi).le.trans hq)) (norm_nonneg _)).trans h
      _ = _ := by simp
  have hs : 1 ≤ 2 * ‖s‖ := by
    have he := norm_sub_norm_le (d:ℂ) s
    rw [Complex.norm_natCast] at he
    linarith [show (1:ℝ) ≤ d by exact_mod_cast hd]
  rw [← geom_sum_mul_neg,norm_mul,← mul_assoc]
  exact le_mul_of_one_le_left (norm_nonneg _) hs

private theorem distance {z : ℂ} (hz : ‖z‖ = 1) {i j Q : ℕ} (hi : i ≤ Q)
    (hj : j ≤ Q) (hne : i ≠ j) (h : (Q:ℝ) * ‖1-z‖ ≤ 1/2) :
    ‖1-z‖ ≤ 2 * ‖z^i-z^j‖ := by
  have aux {a b : ℕ} (hab : a < b) (hb : b ≤ Q) :
      ‖1-z‖ ≤ 2 * ‖z^a-z^b‖ := by
    have he : z^a-z^b = z^a * (1-z^(b-a)) := by
      rw [mul_sub, mul_one,← pow_add, Nat.add_sub_of_le hab.le]
    rw [he, norm_mul,norm_pow,hz,one_pow,one_mul]
    exact lower hz (by omega) (by omega) h
  rcases lt_or_gt_of_ne hne with he|he
  · exact aux he hj
  · simpa only [norm_sub_rev (z^j) (z^i)] using aux he hi

/-- A single geometric bound controls all off-diagonal entries for
the chosen finite set of dilations. -/
theorem cross {z : ℂ} (hz : ‖z‖ = 1) {i j Q : ℕ} (hi : i ≤ Q)
    (hj : j ≤ Q) (hne : i ≠ j) (h : (Q:ℝ) * ‖1-z‖ ≤ 1/2) (M : ℕ) :
    ‖∑ n ∈ range M, (z^i)^n * star ((z^j)^n)‖ * ‖1-z‖ ≤ 4 := by
  let u := z^i * star (z^j)
  have hu : ‖u‖ = 1 := by simp [u,norm_pow,hz]
  have hsep : ‖1-z‖ ≤ 2 * ‖1-u‖ := by
    have hw : z^j * star (z^j) = 1 := by
      rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pow,hz]
      simp
    have hw' : 1-u = (z^j-z^i) * star (z^j) := by rw [sub_mul,hw]
    rw [hw', norm_mul, norm_star,norm_pow,hz,one_pow,mul_one,norm_sub_rev (z^j) (z^i)]
    exact distance hz hi hj hne h
  have hs : ‖∑ n ∈ range M, u^n‖ * ‖1-u‖ ≤ 2 := by
    rw [← norm_mul, geom_sum_mul_neg]
    exact (norm_sub_le _ _).trans (by simp [norm_pow,hu]; norm_num)
  have he (n : ℕ) : (z^i)^n * star ((z^j)^n) = u^n := by
    unfold u
    rw [mul_pow, star_pow (z^j)]
  simp_rw [he]
  exact (mul_le_mul_of_nonneg_left hsep (norm_nonneg _)).trans (by linarith only [hs])

end Collatz.Additive
