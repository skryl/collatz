import Collatz.CarryBlock

/-!
# An adaptive mixture with a uniform public digit

Use an explicit regular-mode probability based on the total deviation
of the low digit. The remaining probability fills the digit deficits.
The reserve cost is bounded by a constant times that deviation.
-/

namespace Collatz.Carry.Adaptive.Setup
noncomputable section
open Finset
variable (g : Setup) (p : Law g.Digit)

def dev := ∑ d, |p.p d - 1/(g.q:ℝ)|

theorem dev_nonneg : 0 ≤ g.dev p := sum_nonneg (fun _ _ => abs_nonneg _)

def rate : ℝ := (1 + (g.q:ℝ)*g.dev p)⁻¹

theorem rate_pos : 0 < g.rate p := by
  have := g.dev_nonneg p
  unfold rate
  positivity

theorem rate_id : g.rate p * (1+(g.q:ℝ)*g.dev p) = 1 := by
  have := g.dev_nonneg p
  unfold rate
  exact inv_mul_cancel₀ (by positivity)

theorem rate_le : g.rate p ≤ 1 := by
  have hn := mul_nonneg (g.rate_pos p).le
    (mul_nonneg (Nat.cast_nonneg g.q) (g.dev_nonneg p))
  linarith only [hn,g.rate_id p]

theorem reserve_le : 1 - g.rate p ≤ (g.q:ℝ)*g.dev p := by
  have hn := mul_le_mul_of_nonneg_right (g.rate_le p)
    (mul_nonneg (Nat.cast_nonneg g.q) (g.dev_nonneg p))
  linarith only [hn,g.rate_id p]

theorem rate_dom (x : g.Digit) : g.rate p * p.p x ≤ 1/(g.q:ℝ) := by
  have hm : p.p x - 1/(g.q:ℝ) ≤ g.dev p :=
    (le_abs_self _).trans (single_le_sum (s := univ)
      (f := fun d => |p.p d - 1/(g.q:ℝ)|) (fun _ _ => abs_nonneg _) (mem_univ x))
  have hq : (0:ℝ) < g.q := Nat.cast_pos.mpr g.qpos
  have hl := (le_div_iff₀ hq).mp (show p.p x - g.dev p ≤ 1/(g.q:ℝ) by linarith only [hm])
  apply (le_div_iff₀ hq).mpr
  linarith only [mul_le_mul_of_nonneg_left hl (g.rate_pos p).le,g.rate_id p]

def rest (d : g.Digit) : ℝ :=
  1/(g.q:ℝ) - ∑ i : Fin g.N, (g.rate p / g.N) * p.p (d - g.regularAdd i)

theorem rest_nonneg (d : g.Digit) : 0 ≤ g.rest p d := by
  have hn : (0 : ℝ) < g.N := Nat.cast_pos.mpr g.Npos
  apply sub_nonneg.mpr
  calc
    _ ≤ ∑ _ : Fin g.N, (1/(g.q:ℝ)) / g.N := by
      refine sum_le_sum fun i _ => ?_
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (g.rate_dom p _) hn.le
    _ = _ := by simp [mul_div_cancel₀ _ hn.ne']

theorem rest_total : ∑ d, g.rest p d = 1 - g.rate p := by
  have hn : (0 : ℝ) < g.N := Nat.cast_pos.mpr g.Npos
  have hq : (0 : ℝ) < g.q := Nat.cast_pos.mpr g.qpos
  have hs (i : Fin g.N) : ∑ d, p.p (d - g.regularAdd i) = 1 :=
    ((Equiv.subRight (g.regularAdd i)).sum_comp p.p).trans p.total
  unfold rest
  rw [sum_sub_distrib, sum_comm (f := fun d i =>
    (g.rate p / g.N) * p.p (d - g.regularAdd i))]
  simp only [← mul_sum, hs,mul_one,sum_const,card_univ,ZMod.card,Fintype.card_fin,nsmul_eq_mul]
  rw [mul_div_cancel₀ _ hn.ne',mul_div_cancel₀ _ hq.ne']

def weight : g.Draw → ℝ
  | .inl _ => g.rate p / g.N
  | .inr a => g.rest p a.1 / g.R

theorem reserve_total : ∑ a : g.Digit × Fin g.R, g.weight p (.inr a) = 1 - g.rate p := by
  have hr : (0 : ℝ) < g.R := Nat.cast_pos.mpr g.Rpos
  rw [Fintype.sum_prod_type]
  simp only [weight,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul, mul_div_cancel₀ _ hr.ne', rest_total]

def blend : Law g.Draw where
  p := g.weight p
  nonneg a := by
    cases a with
    | inl i => exact div_nonneg (g.rate_pos p).le (Nat.cast_nonneg _)
    | inr u => exact div_nonneg (g.rest_nonneg p _) (Nat.cast_nonneg _)
  total := by
    have hn : (0 : ℝ) < g.N := Nat.cast_pos.mpr g.Npos
    rw [Fintype.sum_sum_type, g.reserve_total]
    simp [weight,mul_div_cancel₀ _ hn.ne']

theorem digit_fair (d : g.Digit) :
    (p.expct fun x => (g.blend p).expct fun a =>
      if g.digit (g.showDraw x a) = d then 1 else 0) = 1 / (g.q : ℝ) := by
  have hr : (0 : ℝ) < g.R := Nat.cast_pos.mpr g.Rpos
  have inner (x : g.Digit) :
      ((g.blend p).expct fun a => if g.digit (g.showDraw x a) = d then 1 else 0) =
        (∑ i, if x = d - g.regularAdd i then g.rate p / g.N else 0) + g.rest p d := by
    unfold Law.expct
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    apply congrArg₂ (· + ·)
    · refine sum_congr rfl fun i _ => ?_
      by_cases h : x + g.regularAdd i = d
      · simp only [digit,showDraw,eq_sub_iff_add_eq,h,ite_true,mul_one,blend,weight]
      · simp only [show g.digit (g.showDraw x (.inl i)) ≠ d from h, ite_false,mul_zero,mt eq_sub_iff_add_eq.mp h]
    · rw [sum_eq_single d]
      · have h (i : Fin g.R) : g.digit (g.showDraw x (.inr (d,i))) = d := rfl
        simp only [h,ite_true,mul_one,blend,weight,sum_const,card_univ,
          Fintype.card_fin,nsmul_eq_mul,mul_div_cancel₀ _ hr.ne']
      · intro e _ he
        apply sum_eq_zero
        intro i _
        simp only [show g.digit (g.showDraw x (.inr (e,i))) ≠ d from he,ite_false,mul_zero]
      · simp
  simp only [inner]
  rw [Law.add p, Law.const, Law.sum_expct p univ
    (fun x i => if x = d - g.regularAdd i then g.rate p / g.N else 0)]
  have h (i : Fin g.N) :
      (p.expct fun x => if x = d - g.regularAdd i then g.rate p / g.N else 0) =
      g.rate p / g.N * p.p (d-g.regularAdd i) := by
    simp [Law.expct,mul_comm]
  simp_rw [h]
  unfold rest
  ring

theorem cost_le (x : g.Digit) :
    ((g.blend p).expct fun a => (g.expense (g.showDraw x a) : ℝ)) ≤
      g.A + ((g.B:ℝ)*g.q)*g.dev p := by
  have hn : (0 : ℝ) < g.N := Nat.cast_pos.mpr g.Npos
  unfold Law.expct
  rw [Fintype.sum_sum_type]
  have hc (i : Fin g.N) :
      (g.blend p).p (.inl i) * (g.expense (g.showDraw x (.inl i)) : ℝ)
        = (g.rate p / g.N)*g.A := rfl
  simp only [hc,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [← mul_assoc,mul_div_cancel₀ _ hn.ne']
  calc
    _ ≤ g.rate p * g.A +
        ∑ i : g.Digit × Fin g.R, g.weight p (.inr i) * (g.B:ℝ) := by
      apply add_le_add_right
      refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ ((g.blend p).nonneg _)
      exact_mod_cast (show g.expense (g.showDraw x (.inr i)) ≤ g.B by
        rw [g.expense_backup]
        exact (g.spend_pos _ _).2)
    _ ≤ _ := by
      rw [← sum_mul, g.reserve_total]
      have h := mul_le_mul_of_nonneg_right (g.reserve_le p) (Nat.cast_nonneg g.B)
      linarith only [h, mul_nonneg (sub_nonneg.mpr (g.rate_le p)) (Nat.cast_nonneg g.A)]

def envelope : g.Record → ℝ
  | .inl _ => g.rate p / g.N
  | .inr r => g.rest p r.1 / g.R

theorem envelope_nonneg (r : g.Record) : 0 ≤ g.envelope p r := by
  cases r with
  | inl d => exact div_nonneg (g.rate_pos p).le (Nat.cast_nonneg _)
  | inr u => exact div_nonneg (g.rest_nonneg p _) (Nat.cast_nonneg _)

theorem envelope_exact (x : g.Digit) (a : g.Draw) :
    (g.blend p).p a = g.envelope p (g.showDraw x a) := by cases a <;> rfl

def theta := max ((g.q:ℝ) / g.N) (2 * (g.B:ℝ) / g.R)

theorem theta_pos : 0 < g.theta :=
  lt_of_lt_of_le (div_pos (Nat.cast_pos.mpr g.qpos) (Nat.cast_pos.mpr g.Npos)) (le_max_left _ _)

theorem theta_lt : g.theta < 1 := by
  apply max_lt
  · rw [div_lt_iff₀ (Nat.cast_pos.mpr g.Npos),one_mul]
    exact_mod_cast g.qlt
  · rw [div_lt_iff₀ (Nat.cast_pos.mpr g.Rpos),one_mul]
    exact_mod_cast g.Blt

theorem total_envelope : ∑ r, g.envelope p r ≤ g.theta := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [envelope, sum_const, card_univ, ZMod.card, Fintype.card_fin,
      Fintype.card_prod,Fintype.card_bool,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
  rw [← mul_sum,← sum_div,g.rest_total]
  calc
    _ = g.q / (g.N:ℝ) * g.rate p + 2 * g.B / (g.R:ℝ) * (1 - g.rate p) := by ring
    _ ≤ g.theta * g.rate p + g.theta * (1 - g.rate p) := by
      exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (g.rate_pos p).le)
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.mpr (g.rate_le p)))
    _ = _ := by ring

end
end Collatz.Carry.Adaptive.Setup
