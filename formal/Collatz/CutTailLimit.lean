import Collatz.CutTailCount

/-!
# Uniform density of exceptional pairs at growing ternary depths
-/

namespace Collatz.Cut.Tail

open Finset Function Filter
open scoped Classical

open scoped Topology

noncomputable def rate (M : ℕ) : ℝ := 233/147*(225/(4*(8*(M:ℝ)+11)))

theorem rate_pos (M : ℕ) : 0 < rate M := by unfold rate; positivity

/-- A bound uniform over all bit lengths and all depths up to A+1. -/
def DensityRate (ρ : ℝ) : Prop :=
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A U : ℕ,
      ((exceptions (A+1) U).ncard : ℝ) ≤ ρ*U+C*3^A

theorem densityRate_of_bound {I : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ A U : ℕ, ((exceptions (A+1) U).ncard:ℝ) ≤
      I + ((horizon A U:ℝ)+period A)*c) : DensityRate (233/147*c) := by
  let T := waitTime 8194
  refine ⟨(I:ℝ)+(4+T)*c,add_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (add_nonneg (by norm_num) (Nat.cast_nonneg _)) hc),?_⟩
  intro A U
  have hp : A+1 ≤ 3^A := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by decide) A)
  have hp' : (A:ℝ)+1 ≤ 3^A := by exact_mod_cast hp
  have hr : ((233*U+146)/147:ℕ) * 147 ≤ 233*U+146 := Nat.div_mul_le_self _ _
  have hr' : (((233*U+146)/147:ℕ):ℝ)*147 ≤ 233*U+146 := by exact_mod_cast hr
  have hl : (horizon A U:ℝ)+period A ≤ 233/147*U+(4+(T:ℝ))*3^A := by
    unfold horizon period
    push_cast
    have hh := mul_le_mul_of_nonneg_left (one_le_pow₀ (show (1:ℝ) ≤ 3 by norm_num) (n:=A))
      (Nat.cast_nonneg (α:=ℝ) T)
    unfold T at *
    linarith only [hr',hp',hh, Nat.cast_nonneg (α:=ℝ) A]
  apply (h A U).trans
  have ht := mul_le_mul_of_nonneg_left (one_le_pow₀ (show (1:ℝ) ≤ 3 by norm_num) (n:=A))
    (Nat.cast_nonneg (α:=ℝ) (I))
  linarith only [mul_le_mul_of_nonneg_right hl hc,ht]

theorem depth_bound {M : ℕ} (hM : 0 < M)
    (hm : ∀ x : ℕ, 0 < x → x < M → Reaches x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A U : ℕ,
      ((exceptions (A+1) U).ncard : ℝ) ≤ rate M*U+C*3^A :=
  densityRate_of_bound (c:=225/(4*(8*(M:ℝ)+11))) (by positivity)
    (count_bound_of_check hM hm)

def Slow (A : ℕ → ℕ) := Tendsto (fun U => (3:ℝ)^A U/U) atTop (𝓝 0)

theorem slow_fixed (a : ℕ) : Slow (fun _ => a) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

/-- The depth can increase with the sample of relative counts. -/
theorem DensityRate.density {ρ : ℝ} (hr : DensityRate ρ)
    {A : ℕ → ℕ} (hA : Slow A)
    {c : ℝ} (hc : ρ < c) :
    ∀ᶠ U : ℕ in atTop, ((exceptions (A U+1) U).ncard:ℝ) < c*U := by
  obtain ⟨C,_,h⟩ := hr
  have hu := Tendsto.const_mul C hA
  rw [mul_zero] at hu
  filter_upwards [hu.eventually_lt_const (sub_pos.mpr hc),eventually_gt_atTop (0:ℕ)] with U hh hU
  rw [← mul_div_assoc, div_lt_iff₀ (Nat.cast_pos.mpr hU)] at hh
  linarith only [hh,h (A U) U]

theorem density_bound {M : ℕ} (hM : 0 < M)
    (hm : ∀ x : ℕ, 0 < x → x < M → Reaches x) {A : ℕ → ℕ} (hA : Slow A)
    {c : ℝ} (hc : rate M < c) :
    ∀ᶠ U : ℕ in atTop, ((exceptions (A U+1) U).ncard:ℝ) < c*U :=
  DensityRate.density (ρ:=rate M) (depth_bound hM hm) hA hc

theorem verified_density {A : ℕ → ℕ} (hA : Slow A) :
    ∀ᶠ U : ℕ in atTop, 735 * (exceptions (A U+1) U).ncard < U := by
  have h := density_bound (M:=8194) (by decide) (@Phase.reaches_small) hA
    (c:=1/735) (by norm_num [rate])
  filter_upwards [h] with U hu
  exact_mod_cast (show 735*((exceptions (A U+1) U).ncard:ℝ)<U by linarith)

end Collatz.Cut.Tail
