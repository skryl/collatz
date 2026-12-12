import Collatz.HarmonicBase

/-!
# From one parity to a harmonic boundary term
-/

namespace Collatz.Harmonic

open Finset Filter Topology Collatz.Clock Collatz.Mean
open scoped Classical

theorem step (m n : ℕ) :
    sign m n / m = f m (shortcut n) - f m n + sign 0 n / m := by
  have h := (Bias.excess_add 1 m n).symm.trans
    ((congrArg (fun t => Bias.excess t n) (Nat.add_comm 1 m)).trans
      (Bias.excess_add m 1 n))
  have he (n : ℕ) : Bias.excess 1 n = sign 0 n := by
    simp [Bias.excess, sign, oddInputs]
  rw [he, he, Function.iterate_one] at h
  rw [f,f,← sub_div,← add_div]
  apply congrArg (fun x : ℝ => x/m)
  exact show 2 * (↑(shortcut^[m] n%2):ℝ) - 1 =
    Bias.excess m (shortcut n) - Bias.excess m n + sign 0 n by
      have : sign 0 (shortcut^[m] n) = sign m n := rfl
      rw [this] at h
      change sign m n = _
      linarith only [h]

private theorem pair_sum (g : ℕ → ℝ) {A B : ℕ} (h : A ≤ B) :
    ∑ n ∈ Ico (2*A) (2*B), g n = ∑ x ∈ Ico A B, (g (2*x)+g (2*x+1)) := by
  induction B, h using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    rw [Nat.mul_succ,show 2*b+2=2*b+1+1 from rfl,
      sum_Ico_succ_top (by omega),sum_Ico_succ_top (by omega), ih, sum_Ico_succ_top hb,
      add_assoc]

private theorem three_sum (m : ℕ) {A B : ℕ} (h : A ≤ B) :
    J (f m) (3*A) (3*B) + J (error m) (3*A) (3*B) =
      ∑ x ∈ Ico A B, 3 * f m (3*x+2) / (↑(3*x+2:ℕ):ℝ) := by
  unfold J
  rw [← sum_add_distrib]
  induction B, h using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    rw [Nat.mul_succ,show 3*b+3=3*b+1+1+1 from rfl,
      sum_Ico_succ_top (by omega),sum_Ico_succ_top (by omega),
      sum_Ico_succ_top (by omega),ih,sum_Ico_succ_top hb]
    simp only [error, Nat.mul_mod_right,Nat.add_mod,zero_add, Nat.mod_mod]
    norm_num
    ring

private theorem pair_error {m x : ℕ} (hm : 0 < m) (hx : 0 < x) :
    |(sign m (2*x) / (↑(2*x:ℕ):ℝ) + sign m (2*x+1) / (↑(2*x+1:ℕ):ℝ)) / m -
      ((f m x / x + 3*f m (3*x+2) / (↑(3*x+2:ℕ):ℝ))/2 -
        (f m (2*x)/(↑(2*x:ℕ):ℝ) + f m (2*x+1)/(↑(2*x+1:ℕ):ℝ)))| ≤
      2 / (x:ℝ) - 2 / ((x:ℝ)+1) := by
  have h₀ : sign 0 (2*x) = -1 := by simp [sign]
  have h₁ : sign 0 (2*x+1) = 1 := by norm_num [sign,Nat.add_mod]
  rw [add_div,div_right_comm _ _ (m:ℝ),div_right_comm (sign m (2*x+1)) _ (m:ℝ),
    step,step,shortcut_even,shortcut_odd,h₀,h₁]
  push_cast
  have hp : 0 < (x:ℝ) := by positivity
  have hpm : 1 ≤ (m:ℝ) := Nat.one_le_cast.mpr hm
  let D := (x:ℝ)*(x+1)
  let D₁ := (2*(x:ℝ)+1)*(6*x+4)
  let D₂ := (m:ℝ)*(2*x)*(2*x+1)
  have hd₁ : D ≤ D₁ := mul_le_mul (by linarith only [hp]) (by linarith only [hp])
    (by positivity) (by positivity)
  have hd₂ : D ≤ D₂ := mul_le_mul
    (by nlinarith only [hp,hpm]) (by linarith only [hp]) (by positivity) (by positivity)
  have hd : 0 < D := by unfold D; positivity
  have hh : |f m (3*x+2)/D₁| ≤ 1/D := by
    rw [abs_div,abs_of_pos (hd.trans_le hd₁)]
    exact (div_le_div_of_nonneg_right (f_bound _ _) (hd.trans_le hd₁).le).trans
      (one_div_le_one_div_of_le hd hd₁)
  have hh' : |1/D₂| ≤ 1/D := by
    rw [abs_of_pos (div_pos zero_lt_one (hd.trans_le hd₂))]
    exact one_div_le_one_div_of_le hd hd₂
  have he : 2/(x:ℝ) - 2/(x+1:ℝ) = 1/D + 1/D := by
    unfold D
    field_simp
    ring
  rw [he]
  apply le_trans _ (add_le_add hh hh')
  refine le_trans (le_of_eq ?_) (abs_sub _ _)
  apply congrArg abs
  unfold D₁ D₂
  field_simp
  ring

private theorem error_sum {A B : ℕ} (h : A ≤ B) :
    (∑ x ∈ Ico A B, (2/(x:ℝ) - 2/((x:ℝ)+1))) = 2/(A:ℝ) - 2/(B:ℝ) := by
  induction B, h using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    rw [sum_Ico_succ_top hb,ih,Nat.cast_succ]
    ring

private theorem telescoping (g : ℕ → ℝ) {A B : ℕ} (h : A ≤ B) :
    (J g A B + J g (3*A) (3*B))/2 - J g (2*A) (2*B) = L g A - L g B := by
  unfold L J
  simp only [sum_Ico_eq_sub _ h,sum_Ico_eq_sub _ (show 3*A ≤ 3*B by omega),
    sum_Ico_eq_sub _ (show 2*A ≤ 2*B by omega), sum_Ico_eq_sub _ (show A ≤ 2*A by omega),
    sum_Ico_eq_sub _ (show A ≤ 3*A by omega), sum_Ico_eq_sub _ (show B ≤ 2*B by omega),
    sum_Ico_eq_sub _ (show B ≤ 3*B by omega)]
  ring

/-- The change-of-variables estimate. Only the discrepancy on the
residue 2 modulo 3 and the two endpoint scales remain. -/
theorem flow {m A B : ℕ} (hm : 0 < m) (ha : 0 < A) (h : A ≤ B) :
    |J (sign m) (2*A) (2*B)/m - (L (f m) A - L (f m) B +
      J (error m) (3*A) (3*B)/2)| ≤ 2/(A:ℝ) := by
  rw [← telescoping _ h,show (J (f m) A B + J (f m) (3*A) (3*B))/2 -
        J (f m) (2*A) (2*B) + J (error m) (3*A) (3*B)/2 =
      (J (f m) A B + (J (f m) (3*A) (3*B)+J (error m) (3*A) (3*B)))/2 -
        J (f m) (2*A) (2*B) by ring,three_sum m h]
  unfold J
  rw [pair_sum _ h,pair_sum _ h,← sum_add_distrib, Finset.sum_div, Finset.sum_div,
    ← sum_sub_distrib,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine le_trans (sum_le_sum fun x hx => pair_error hm (ha.trans_le (mem_Ico.mp hx).1)) ?_
  rw [error_sum h]
  exact sub_le_self _ (by positivity)

end Collatz.Harmonic
