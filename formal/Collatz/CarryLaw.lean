import Collatz.CarryPredict
import Collatz.CarryGain

/-! # Finite conditional laws for the digit argument -/

namespace Collatz.Carry

open Finset
noncomputable section

structure Law (Ω : Type*) [Fintype Ω] where
  p : Ω → ℝ
  nonneg : ∀ x, 0 ≤ p x
  total : ∑ x, p x = 1

namespace Law

variable {Ω H B : Type*} [Fintype Ω] [Fintype H] [Fintype B] (μ : Law Ω)

def expct (f : Ω → ℝ) : ℝ := ∑ z, μ.p z * f z

theorem mono {f g : Ω → ℝ} (h : ∀ z, f z ≤ g z) :
    μ.expct f ≤ μ.expct g :=
  sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (h z) (μ.nonneg z)

@[simp] theorem const (a : ℝ) : μ.expct (fun _ => a) = a := by
  rw [expct, ← sum_mul, μ.total, one_mul]

theorem bounded {f : Ω → ℝ} {a b : ℝ} (h : ∀ z, f z ∈ Set.Icc a b) :
    μ.expct f ∈ Set.Icc a b := by
  constructor
  · exact (μ.const a).symm.le.trans (μ.mono fun z => (h z).1)
  · exact (μ.mono fun z => (h z).2).trans_eq (μ.const b)

theorem add (f g : Ω → ℝ) :
    μ.expct (fun x => f x + g x) = μ.expct f + μ.expct g := by
  simp only [expct, mul_add, sum_add_distrib]

theorem sub (f g : Ω → ℝ) :
    μ.expct (fun x => f x - g x) = μ.expct f - μ.expct g := by
  simp only [expct, mul_sub, sum_sub_distrib]

theorem scale (a : ℝ) (f : Ω → ℝ) :
    μ.expct (fun x => a * f x) = a * μ.expct f := by
  unfold expct
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem scale_right (a : ℝ) (f : Ω → ℝ) :
    μ.expct (fun x => f x * a) = μ.expct f * a := by
  simp only [expct, ← mul_assoc, ← sum_mul]

theorem sum_expct {ι : Type*} (t : Finset ι) (f : Ω → ι → ℝ) :
    μ.expct (fun x => ∑ i ∈ t, f x i) = ∑ i ∈ t, μ.expct fun x => f x i := by
  simp only [expct, mul_sum]
  exact sum_comm

variable [DecidableEq H]

def push (f : Ω → H) : Law H where
  p y := ∑ x, cell f y μ.p x
  nonneg y := sum_nonneg fun x _ => by
    unfold cell
    split
    · exact μ.nonneg x
    · exact le_rfl
  total := by
    rw [sum_comm]
    simp [cell, μ.total]

theorem expct_push (f : Ω → H) (g : H → ℝ) :
    (μ.push f).expct g = μ.expct (fun x => g (f x)) := by
  unfold expct
  simp only [push, sum_mul]
  rw [sum_comm]
  simp [cell, ite_mul]

/-- The value on empty fibers is immaterial. -/
def post (f : Ω → H) (u : H) : Law Ω where
  p x := if (μ.push f).p u = 0 then μ.p x else cell f u μ.p x / (μ.push f).p u
  nonneg x := by
    split
    · exact μ.nonneg _
    · apply div_nonneg _ ((μ.push f).nonneg _)
      unfold cell
      split <;> [exact μ.nonneg _; exact le_rfl]
  total := by
    by_cases hz : (μ.push f).p u = 0
    · simp only [hz, ite_true, μ.total]
    · simp only [hz, ite_false, ← sum_div]
      exact div_self hz

theorem disintegrate (f : Ω → H) (u : H) (x : Ω) :
    (μ.push f).p u * (μ.post f u).p x = cell f u μ.p x := by
  simp only [post]
  split
  · rename_i hz
    rw [hz, zero_mul]
    have hn (y : Ω) : 0 ≤ cell f u μ.p y := by
      unfold cell
      split <;> [exact μ.nonneg _; exact le_rfl]
    exact le_antisymm (hn x)
      ((single_le_sum (s := univ) (f := cell f u μ.p) (fun z _ => hn z)
        (mem_univ x)).trans_eq hz)
  · rename_i hz
    exact mul_div_cancel₀ _ hz

theorem tower (f : Ω → H) (g : H → Ω → ℝ) :
    (μ.push f).expct (fun u => (μ.post f u).expct (g u)) =
      μ.expct (fun x => g (f x) x) := by
  simp only [expct, mul_sum, ← mul_assoc, μ.disintegrate]
  rw [sum_comm]
  simp [cell, ite_mul]

theorem expct_p_indicator (f : Ω → H) (u : H) :
    μ.expct (fun x => if f x ≠ u then 1 else 0) = 1 - (μ.push f).p u := by
  simp only [expct, push]
  rw [← μ.total, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : f x = u <;> simp [hx,cell,μ.total]

theorem uncertainty_eq (d : Ω → H) :
    uncertainty d μ.p = failure (μ.push d).p := by
  have aux (x : Ω) : (∑ y, if d x = d y then 0 else μ.p x * μ.p y) =
      μ.p x * (1 - (μ.push d).p (d x)) := by
    rw [← expct_p_indicator]
    simp only [expct, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    by_cases h : d x = d y <;> simp [h, Ne.symm]
  unfold uncertainty
  simp_rw [aux]
  change μ.expct (fun x => 1 - (μ.push d).p (d x)) = _
  rw [sub, const, ← expct_push]
  simp only [expct, failure, sq]

variable [DecidableEq B]

def posterior (f : Ω → H) (d : Ω → B) (u : H) := (μ.post f u).push d

theorem calibrate (f : Ω → H) (d : Ω → B) (g : H → B) :
    μ.expct (fun x => if d x ≠ g (f x) then 1 else 0) =
    μ.expct (fun x => 1 - (μ.posterior f d (f x)).p (g (f x))) := by
  rw [← μ.tower f (fun u x => if d x ≠ g u then 1 else 0)]
  simp only [expct_p_indicator, posterior, expct_push]

theorem predicted [Nonempty B] {S : Type*} [Fintype S] {n : ℕ}
    (summary : Ω → S) (word : Ω → Fin n → B)
    (hinj : Function.Injective (fun x => (summary x, word x)))
    (state : Fin n → Ω → H) (hc : Causal summary word state)
    (w : S → ℝ) (hw : ∀ s, 0 ≤ w s) (h : ∀ z, μ.p z ≤ w (summary z))
    {x : ℝ} (hx : 0 < x) (hxu : x ≤ 1) {m : ℕ}
    (ht : (∑ s, w s) * (1 + Fintype.card B * x)^n ≤ x^m / 2) :
    (m:ℝ)/2 ≤ ∑ i, μ.expct fun z =>
      failure (μ.posterior (state i) (fun t => word t i) (state i z)).p := by
  exact predictor_lower summary word hinj state hc μ.p μ.nonneg μ.total w hw h
    (fun i y => (μ.posterior (state i) (fun z => word z i) y).p)
    (fun _ _ => (μ.posterior _ _ _).nonneg) (fun _ _ => (μ.posterior _ _ _).total)
    (fun i => μ.calibrate (state i) (fun t => word t i)) hx hxu ht

end Law
end
end Collatz.Carry
