import Collatz.CarryCondition

/-! # Supporting tests for continuation and collision scores -/

namespace Collatz.Carry
open Finset
noncomputable section

variable {G B : Type*} [Fintype G] [Fintype B] [DecidableEq B]

private theorem cell_eval (p : G → ℝ) (d : G → B) (f : B → G → ℝ) :
    ∑ x, p x * f (d x) x = ∑ b, ∑ x, cell d b p x * f b x := by
  rw [sum_comm]
  simp [cell, ite_mul]

private def delta (d : G → B) (p : G → ℝ) (b : B) :=
  (∑ x, cell d b p x) - (∑ x, p x)/(Fintype.card B : ℝ)

private theorem bias_eval (d : G → B) (p : G → ℝ) (a : B → ℝ) :
    (∑ x, p x * ((a (d x) - (∑ b, a b)/(Fintype.card B:ℝ))/2)) =
      (∑ b, delta d p b * a b) / 2 := by
  simp only [← mul_div_assoc, mul_sub, sum_sub_distrib, ← sum_div, ← sum_mul]
  rw [cell_eval p d (fun b _ => a b)]
  simp only [delta, sub_mul, ← sum_mul, sum_sub_distrib, ← mul_sum]
  ring

private theorem bias_support (d : G → B) (p : G → ℝ) :
    ∃ f : G → ℝ, (∑ x, p x * f x) = bias d p ∧
      ∀ r : G → ℝ, (∑ x, r x * f x) ≤ bias d r := by
  let a (b : B) : ℝ := if 0 ≤ delta d p b then 1 else -1
  refine ⟨fun x => (a (d x) - (∑ b, a b)/(Fintype.card B:ℝ))/2, ?_, ?_⟩
  · rw [bias_eval]
    congr 1
    apply sum_congr rfl
    intro b _
    change delta d p b * a b = |delta d p b|
    unfold a
    split
    · rw [abs_of_nonneg (by assumption),mul_one]
    · rw [abs_of_neg (lt_of_not_ge (by assumption)),mul_neg_one]
  · intro r
    rw [bias_eval]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    refine sum_le_sum fun b _ => ?_
    change delta d r b * a b ≤ |delta d r b|
    unfold a
    split
    · rw [mul_one]
      exact le_abs_self _
    · rw [mul_neg_one]
      exact neg_le_abs _

private theorem window_support (d : ℕ → G → B) (k g : ℕ) (p : G → ℝ) :
    ∃ f : G → ℝ, (∑ x, p x * f x) = value d k g p ∧
      ∀ r : G → ℝ, (∑ x, r x * f x) ≤ value d k g r := by
  induction k generalizing g p with
  | zero => exact ⟨fun _ => 0, by simp [value], fun _ => by simp [value]⟩
  | succ k ih =>
    rw [value]
    rcases le_total (bias (d g) p) (∑ u, value d k (g+1) (cell (d g) u p)) with h | h
    · rw [max_eq_right h]
      choose f he hl using fun u => ih (g+1) (cell (d g) u p)
      refine ⟨fun x => f (d g x) x, ?_, ?_⟩
      · rw [cell_eval p (d g) f]
        exact sum_congr rfl fun i _ => he i
      · intro r
        rw [cell_eval r (d g) f, value]
        exact le_max_of_le_right (sum_le_sum fun i _ => hl i _)
    · rw [max_eq_left h]
      obtain ⟨f,he,hl⟩ := bias_support (d g) p
      exact ⟨f,he,fun r => by rw [value]; exact le_max_of_le_left (hl r)⟩

theorem value_support (d : ℕ → G → B) (k g : ℕ) : Law.Supports (value d k g) := by
  intro μ
  obtain ⟨f,he,hl⟩ := window_support d k g μ.p
  exact ⟨f,he,fun ν => hl ν.p⟩

theorem square_support : Law.Supports (sqMass (G := G)) := by
  intro μ
  let f (x : G) := 2 * μ.p x - sqMass μ.p
  have he (ν : Law G) : ν.expct f = ∑ x, ν.p x * (2 * μ.p x) - sqMass μ.p := by
    unfold f
    rw [Law.sub, Law.const]
    rfl
  refine ⟨f,?_,?_⟩
  · rw [he]
    have hz : (∑ x, μ.p x * (2 * μ.p x)) = 2 * sqMass μ.p := by
      rw [sqMass, mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    linarith only [hz]
  · intro ν
    rw [he, sub_le_iff_le_add, sqMass, sqMass, ← sum_add_distrib]
    exact sum_le_sum fun x _ => by nlinarith only [sq_nonneg (ν.p x - μ.p x)]

end
end Collatz.Carry
