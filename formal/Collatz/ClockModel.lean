import Collatz.ClockCos
import Collatz.ClockRanks

/-!
# One-step stability of the Gaussian clock model

Freeze each child rank at the mean rank and center its clock increment.
The rank error affects both the phase and the Gaussian damping. After
averaging, the first absolute moment controls the change in damping and
the fair cosine estimate supplies the Gaussian increment.
-/

namespace Collatz.Clock

open Finset Collatz.Passage

noncomputable def model (h v u x θ : ℝ) : ℝ :=
  h * ((1 + Real.cos θ * Real.exp (-(v*u^2*x)))/2)

private theorem decay_le_one {r : ℝ} (hr : 0 ≤ r) : |Real.exp (-r)| ≤ 1 := by
  rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  exact neg_nonpos.mpr hr

theorem model_bound {h v u x θ : ℝ} (hh : h ∈ Set.Icc (0:ℝ) 1)
    (hv : 0 ≤ v) (hx : 0 ≤ x) : model h v u x θ ∈ Set.Icc (0:ℝ) 1 := by
  have ha : |Real.cos θ * Real.exp (-(v*u^2*x))| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (decay_le_one (by positivity))).trans
      (Real.abs_cos_le_one _)
  obtain ⟨hl, hu⟩ := abs_le.mp ha
  unfold model
  exact ⟨mul_nonneg hh.1 (by linarith only [hl]),
    (mul_le_of_le_one_right hh.1 (by linarith only [hu])).trans hh.2⟩

private theorem decay_sub {r : ℝ} (hr : 0 ≤ r) (s : ℝ) :
    Real.exp (-r) - Real.exp (-s) ≤ |r-s| := by
  have ha := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (r-s)) (Real.exp_nonneg (-r))
  rw [← Real.exp_add, show r-s + -r = -s by ring] at ha
  have hb := mul_le_mul_of_nonneg_right (neg_le_abs (r-s)) (Real.exp_nonneg (-r))
  have hc := mul_le_of_le_one_right (abs_nonneg (r-s))
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr))
  linarith only [ha, hb, hc]

private theorem decay_dist {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    |Real.exp (-r) - Real.exp (-s)| ≤ |r-s| := by
  exact abs_sub_le_iff.mpr ⟨decay_sub hr _, (decay_sub hs _).trans_eq (abs_sub_comm _ _)⟩

private theorem scale_dist {h : ℝ} (hh : h ∈ Set.Icc (0:ℝ) 1) (p q : ℝ) :
    |h * ((1+p)/2) - h * ((1+q)/2)| ≤ |p-q| := by
  rw [show h * ((1+p)/2) - h * ((1+q)/2) = (h/2)*(p-q) by ring, abs_mul,
    abs_of_nonneg (div_nonneg hh.1 (show (0:ℝ) ≤ 2 by norm_num))]
  exact mul_le_of_le_one_left (abs_nonneg _) ((half_le_self hh.1).trans hh.2)

private theorem model_dist {h v u x y θ φ : ℝ} (hh : h ∈ Set.Icc (0:ℝ) 1)
    (hv : 0 ≤ v) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |model h v u x θ - model h v u y φ| ≤ |θ-φ| + v*u^2*|x-y| := by
  let r := v*u^2*x
  let s := v*u^2*y
  have hr : 0 ≤ r := by unfold r; positivity
  have hs : 0 ≤ s := by unfold s; positivity
  apply (scale_dist hh _ _).trans
  apply (abs_sub_le _ (Real.cos φ * Real.exp (-r)) _).trans
  apply add_le_add
  · change |Real.cos θ * Real.exp (-r) - Real.cos φ * Real.exp (-r)| ≤ _
    rw [← sub_mul, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (decay_le_one hr)).trans
      (Real.abs_cos_sub_cos_le θ φ)
  · rw [← mul_sub, abs_mul]
    apply (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans
    apply (decay_dist hr hs).trans
    unfold r s
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ v*u^2)]

private theorem row_error {a b α d c γ v h x y u θ k g : ℝ}
    (hα : 0 < α) (hd : d = 1 - α/2) (hc : c*d = a+b/2) (hγ : γ = b+c*α)
    (hv : 0 ≤ v) (hh : h ∈ Set.Icc (0:ℝ) 1)
    (hx : 0 ≤ x-d*k) (hy : 0 ≤ y) (he : |y-(x-k+α*g)| ≤ 2) :
    |model h v u y (θ+u*((a*k+b*g) - c*(x-y))) -
      model h v u (x-d*k) (θ+u*γ*(g-k/2))| ≤
      2 * |u| * |c| + v*u^2*(2+α*|g-k/2|) := by
  apply (model_dist hh hv hy hx).trans
  apply add_le_add
  · have ha : a = c*d-b/2 := by linarith only [hc]
    have hp : θ+u*((a*k+b*g) - c*(x-y)) - (θ+u*γ*(g-k/2)) =
        (y-(x-k+α*g))*u*c := by rw [ha, hγ, hd]; ring
    rw [hp, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he (abs_nonneg _)) (abs_nonneg _)
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [show y-(x-d*k) = y-(x-k+α*g)+α*(g-k/2) by rw [hd]; ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_of_pos hα]
    exact add_le_add he le_rfl

private theorem avg_errors {k : ℕ} {f g : ℕ → ℝ} {A D α : ℝ}
    (hD : 0 ≤ D) (hα : 0 < α)
    (he : ∀ w < 2^k, |f w - g w| ≤ A + D*(2+α*|(oddInputs k w:ℝ) - k/2|)) :
    |avg (2^k) f - avg (2^k) g| ≤ A + D*(2+α*(Real.sqrt k/2)) := by
  unfold avg
  rw [← sub_div, abs_div, Nat.cast_pow, Nat.cast_ofNat, abs_of_pos (by positivity : 0 < (2:ℝ)^k),
    ← sum_sub_distrib]
  apply le_trans (b := (∑ w ∈ range (2^k),
    (A + D*(2+α*|(oddInputs k w:ℝ) - k/2|))) / (2:ℝ)^k)
  · exact div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun i hi => he i (mem_range.mp hi))) (by positivity)
  · rw [sum_add_distrib, ← mul_sum, sum_add_distrib, ← mul_sum]
    simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [add_div, mul_div_cancel_left₀ _ (by positivity), mul_div_assoc, add_div,
      mul_div_cancel_left₀ _ (by positivity), mul_div_assoc]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (oddInputs_abs_mean_le_half k) hα.le)) hD)

private theorem avg_scaled_cos (k : ℕ) (h v u x : ℝ) (φ : ℕ → ℝ) :
    avg (2^k) (fun w => model h v u x (φ w)) =
    h * ((1 + ((∑ w ∈ range (2^k), Real.cos (φ w)) / (2:ℝ)^k) *
      Real.exp (-(v*u^2*x)))/2) := by
  unfold avg model
  rw [← mul_sum, ← sum_div, sum_add_distrib, ← sum_mul, sum_const, card_range, nsmul_eq_mul,
    mul_one, Nat.cast_pow, Nat.cast_ofNat, mul_div_assoc, div_right_comm, add_div,
    div_self (by positivity), mul_div_right_comm]

/-- The centered mixture at the deterministic mean rank has only the
fourth-order cosine error. -/
private theorem centered_error {d γ v h x u θ : ℝ} {k : ℕ}
    (hd : 0 < d) (hv : v = γ^2/(8*d)) (hh : h ∈ Set.Icc (0:ℝ) 1)
    (hx : 0 ≤ x-d*k) :
    |avg (2^k) (fun w => model h v u (x-d*k)
      (θ+u*γ*((oddInputs k w:ℝ) - k/2))) - model h v u x θ| ≤
      1/64 * k * (u*γ)^4 := by
  have hv₀ : 0 ≤ v := by rw [hv]; positivity
  have he : -(v*u^2*x) = -((u*γ)^2*(k:ℝ))/8 + -(v*u^2*(x-d*k)) := by
    have h₁ : v*(8*d) = γ^2 := (eq_div_iff (by positivity)).mp hv
    rw [mul_pow, ← h₁]
    ring
  rw [avg_scaled_cos, model, he, Real.exp_add, ← mul_assoc (Real.cos θ)]
  apply (scale_dist hh _ _).trans
  rw [← sub_mul, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (decay_le_one (by positivity))).trans
    (oddInputs_cos_error k u θ γ)

private theorem scale_error {B u α x k v c γ : ℝ}
    (hα : 0 < α) (hv : 0 ≤ v) (hx : 1 ≤ x) (hkx : k ≤ x)
    (hu : |u| * Real.sqrt x ≤ B) :
    2 * |u| * |c| + v*u^2*(2+α*(Real.sqrt k/2)) + 1/64*k*(u*γ)^4 ≤
      (1 + (2*B*|c| + v*B^2*(2+α/2) + 1/64*B^4*γ^4)) / Real.sqrt x := by
  have hs : 1 ≤ Real.sqrt x := Real.one_le_sqrt.mpr hx
  have hsx : 0 ≤ x := zero_le_one.trans hx
  have hp : 0 < Real.sqrt x := zero_lt_one.trans_le hs
  have he := Real.sq_sqrt hsx
  have h₁ : 2 * |u| * |c| * Real.sqrt x ≤ 2*B*|c| := by
    rw [show 2 * |u| * |c| * Real.sqrt x = 2*(|u| * Real.sqrt x)*|c| by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by norm_num)) (abs_nonneg _)
  have h₂ : v*u^2*(2+α*(Real.sqrt k/2))*Real.sqrt x ≤ v*B^2*(2+α/2) := by
    have hl : 2+α*(Real.sqrt k/2) ≤ (2+α/2)*Real.sqrt x := by
      have h := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hkx) hα.le
      linarith only [hs, h]
    calc
      _ ≤ v*u^2*((2+α/2)*Real.sqrt x)*Real.sqrt x :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl (by positivity)) hp.le
      _ = v*(|u| * Real.sqrt x)^2*(2+α/2) := by rw [mul_pow, sq_abs]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hu 2) hv) (by positivity)
  have h₃ : 1/64*k*(u*γ)^4*Real.sqrt x ≤ 1/64*B^4*γ^4 := by
    have hs' : Real.sqrt x ≤ x := by nlinarith only [hs, he]
    have hks : k * Real.sqrt x ≤ (Real.sqrt x)^4 := by
      rw [show Real.sqrt x ^ 4 = (Real.sqrt x ^ 2)^2 by ring, he, sq]
      exact mul_le_mul hkx hs' hp.le hsx
    calc
      _ = k * Real.sqrt x * (1/64*(u*γ)^4) := by ring
      _ ≤ (Real.sqrt x)^4 * (1/64*(u*γ)^4) :=
        mul_le_mul_of_nonneg_right hks (by positivity)
      _ = 1/64*(|u| * Real.sqrt x)^4*γ^4 := by
        rw [mul_pow u γ, mul_pow, ← abs_pow, abs_of_nonneg (by positivity : 0 ≤ u^4)]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hu 4) (by norm_num)) (by positivity)
  rw [le_div_iff₀ hp, add_mul, add_mul]
  exact (add_le_add (add_le_add h₁ h₂) h₃).trans (le_add_of_nonneg_left zero_le_one)

/-- The Gaussian model satisfies the clock recursion up to a uniform
inverse-square-root error on every bounded normalized frequency range.
The child ranks may vary arbitrarily within the two-bit rank bound. -/
theorem model_step {a b α d c γ v h B : ℝ} (hα : 0 < α) (hα₂ : α < 2)
    (hd : d = 1 - α/2) (hc : c = (a+b/2)/d) (hγ : γ = b+c*α) (hv : v = γ^2/(8*d))
    (hh : h ∈ Set.Icc (0:ℝ) 1) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) (x u θ : ℝ) (y : ℕ → ℝ),
      1 ≤ x → (k:ℝ) ≤ x → |u| * Real.sqrt x ≤ B → (∀ w < 2^k, 0 ≤ y w) →
      (∀ w < 2^k, |y w - (x-k+α*oddInputs k w)| ≤ 2) →
      |avg (2^k) (fun w => model h v u (y w)
        (θ+u*((a*k+b*oddInputs k w) - c*(x-y w)))) - model h v u x θ| ≤
        C / Real.sqrt x := by
  have hd₀ : 0 < d := by linarith only [hα₂, hd]
  have hv₀ : 0 ≤ v := by rw [hv]; positivity
  have hc' : c*d = a+b/2 := (eq_div_iff hd₀.ne').mp hc
  refine ⟨1 + (2*B*|c| + v*B^2*(2+α/2) + 1/64*B^4*γ^4), by positivity, ?_⟩
  intro k x u θ y hx hk hu hy he
  have hx' : 0 ≤ x-d*k := sub_nonneg.mpr
    ((mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith only [hd, hα])).trans hk)
  apply (abs_sub_le _ (avg (2^k) (fun w => model h v u (x-d*k)
    (θ+u*γ*((oddInputs k w:ℝ) - k/2)))) _).trans
  apply le_trans _ (scale_error (c := c) (γ := γ) hα hv₀ hx hk hu)
  apply add_le_add _ (centered_error hd₀ hv hh hx')
  exact avg_errors (by positivity) hα fun w hw =>
    row_error hα hd hc' hγ hv₀ hh hx' (hy w hw) (he w hw)

end Collatz.Clock
