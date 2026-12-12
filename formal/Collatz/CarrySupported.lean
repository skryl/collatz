import Collatz.CarryCondition

/-! # Prediction on positive atoms, allowing a different state space at each date -/

namespace Collatz.Carry.Law
open Finset
open scoped Classical
noncomputable section

variable {Ω S B : Type*} [Fintype Ω] [Fintype S] [Fintype B]
    [DecidableEq B] [Nonempty B] (μ : Law Ω)

theorem support_sum (f : Ω → ℝ) (h : ∀ x, μ.p x = 0 → f x = 0) :
    (∑ z : {z // 0 < μ.p z}, f z.val) = ∑ z, f z := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun x => 0 < μ.p x) f]
  have hz : (∑ z : {z // ¬ 0 < μ.p z}, f z.val) = 0 :=
    sum_eq_zero fun z _ => h _ (le_antisymm (not_lt.mp z.property) (μ.nonneg _))
  rw [hz, add_zero]

theorem support_expct (f : Ω → ℝ) :
    (∑ z : {z // 0 < μ.p z}, μ.p z.val * f z.val) = μ.expct f :=
  μ.support_sum (fun z => μ.p z * f z) (fun z h => by rw [h,zero_mul])

theorem predicted_on {n : ℕ} {H : Fin n → Type*} [∀ i, Fintype (H i)]
    [∀ i, DecidableEq (H i)]
    (sm : Ω → S) (wd : Ω → Fin n → B)
    (hinj : ∀ x y, 0 < μ.p x → 0 < μ.p y → sm x = sm y → wd x = wd y → x = y)
    (st : (i : Fin n) → Ω → H i)
    (hc : ∀ (i : Fin n) (x y : Ω), 0 < μ.p x → 0 < μ.p y → sm x = sm y →
      (∀ j < i, wd x j = wd y j) → st i x = st i y)
    (w : S → ℝ) (hw : ∀ s, 0 ≤ w s) (h : ∀ z, μ.p z ≤ w (sm z))
    {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) {m : ℕ}
    (ht : (∑ s, w s) * (1 + Fintype.card B * a)^n ≤ a^m / 2) :
    (m:ℝ)/2 ≤ ∑ i, μ.cost (st i) (fun t => wd t i) failure := by
  let Ω' := {z // 0 < μ.p z}
  let P (z : Ω') := μ.p z.val
  let W (z : Ω') := wd z.val
  let S' (z : Ω') := sm z.val
  let U (i : Fin n) (z : Ω') : Sigma H := ⟨i,st i z.val⟩
  let L (y : Sigma H) := μ.posterior (st y.1) (fun z => wd z y.1) y.2
  have hi : Function.Injective (fun x => (S' x, W x)) := by
    intro x y he
    exact Subtype.ext (hinj _ _ x.property y.property (congrArg Prod.fst he) (congrArg Prod.snd he))
  have hu : Causal S' W U := by
    intro i x y hs hh
    unfold U
    rw [hc i x.val y.val x.property y.property hs hh]
  have hp : ∑ z, P z = 1 := (μ.support_sum μ.p fun _ h => h).trans μ.total
  have hcal (i : Fin n) (g : Sigma H → B) :
      (∑ z, P z * (if W z i ≠ g (U i z) then 1 else 0)) =
      ∑ z, P z * (1 - (L (U i z)).p (g (U i z))) := by
    exact (μ.support_expct (fun z => if wd z i ≠ g ⟨i, st i z⟩ then 1 else 0)).trans
      ((μ.calibrate (st i) (fun t => wd t i) (fun y => g ⟨i,y⟩)).trans
      (μ.support_expct (fun z => 1 - (L ⟨i, st i z⟩).p (g ⟨i, st i z⟩))).symm)
  refine (predictor_lower S' W hi U hu P (fun z => z.property.le) hp w hw (fun z => h z.val)
    (fun _ y => (L y).p) (fun _ y => (L y).nonneg) (fun _ y => (L y).total)
    hcal ha ha' ht).trans_eq ?_
  exact sum_congr rfl (fun i _ =>
    μ.support_expct (fun z => failure (L ⟨i,st i z⟩).p))

end
end Collatz.Carry.Law
