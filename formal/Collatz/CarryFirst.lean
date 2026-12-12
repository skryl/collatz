import Collatz.CarryModel

/-! # From a small initial defect to nearly uniform costs -/

namespace Collatz.Carry

open Finset
noncomputable section

namespace Law

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]

theorem bias_eq (μ : Law A) (d : A → B) :
    2 * bias d μ.p = ∑ b, |(μ.push d).p b - 1 / (Fintype.card B:ℝ)| := by
  simp only [bias, μ.total, push]
  ring

theorem bias_point (μ : Law A) (d : A → B) (b : B) :
    |(μ.push d).p b - 1 / (Fintype.card B:ℝ)| ≤ 2 * bias d μ.p := by
  rw [bias_eq]
  exact single_le_sum (f := fun b => |(μ.push d).p b - 1 / (Fintype.card B:ℝ)|)
    (fun _ _ => abs_nonneg _) (mem_univ b)

theorem bias_expct (μ : Law A) (d : A → B) (f : B → ℝ) {C : ℝ}
    (hf : ∀ b, |f b| ≤ C) :
    |μ.expct (fun x => f (d x)) - (∑ b, f b) / (Fintype.card B:ℝ)| ≤
        C * (2 * bias d μ.p) := by
  rw [bias_eq, ← expct_push, expct, sum_div, ← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => ?_)
  rw [show (μ.push d).p b * f b - f b / (Fintype.card B:ℝ) =
    f b * ((μ.push d).p b - 1 / (Fintype.card B:ℝ)) by ring, abs_mul]
  exact mul_le_mul_of_nonneg_right (hf b) (abs_nonneg _)

theorem abs_expct (μ : Law A) (f : A → ℝ) :
    |μ.expct f| ≤ μ.expct fun x => |f x| := by
  unfold expct
  refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun x _ => ?_)
  rw [abs_mul, abs_of_nonneg (μ.nonneg x)]

end Law

variable (q : ℕ) [NeZero q] (s : Stage)

theorem first_nonneg : 0 ≤ first q s := by
  unfold first
  exact ((s.law.push s.obs).const 0).symm.le.trans
    ((s.law.push s.obs).mono fun _ => bias_nonneg _ _)

theorem first_expct (f : ZMod q → ℝ) {C : ℝ} (hf : ∀ b, |f b| ≤ C) :
    |s.law.expct (fun x => f (s.z x)) - (∑ b, f b) / (q:ℝ)| ≤
       C * (2 * first q s) := by
  let E (o : s.O) := (s.law.post s.obs o).expct fun z => f (s.z z)
  let a := (∑ b, f b) / (q:ℝ)
  have he : (s.law.push s.obs).expct E = s.law.expct (fun x => f (s.z x)) :=
    s.law.tower s.obs (fun _ x => f (s.z x))
  have h (o : s.O) :
      |E o - a| ≤ C * (2 * bias (fun x => (s.z x : ZMod q)) (s.law.post s.obs o).p) := by
    simpa only [E,a,ZMod.card] using
      (s.law.post s.obs o).bias_expct (fun x => (s.z x : ZMod q)) f hf
  have h₁ := ((s.law.push s.obs).abs_expct (fun o => E o - a)).trans
    ((s.law.push s.obs).mono h)
  rw [Law.sub, he, Law.const, Law.scale, Law.scale] at h₁
  exact h₁

theorem first_cost {q : ℕ} [NeZero q] (s : Stage) (f : ZMod q → ℝ)
    (C : ℝ) (hf : ∀ x, f x ∈ Set.Icc 0 C) :
    s.law.expct (fun a => f (↑(s.z a))) ≤ (∑ x, f x) / q + 2*C*first q s := by
  have h := first_expct q s f (C := C) (fun b => by
    simpa only [abs_of_nonneg (hf b).1] using (hf b).2)
  linarith only [(abs_le.mp h).2]

end
end Collatz.Carry
