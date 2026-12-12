import Collatz.PassageBalance
import Collatz.PassageBudget
import Collatz.PassagePower
import Collatz.PassageStep

/-!
# A uniform estimate with a linear deadline

Iterate down the sample sizes. The error budget is a difference of
reciprocals of powers of the binary rank. Its total cost is independent
of the initial rank. A final choice of the transition scale gives an
exponential estimate at every rate strictly weaker than 9659067/10000000.
-/

namespace Collatz.Passage

open Finset
open scoped Classical

private theorem initial (x R V N : ℕ) (A : Finset ℕ)
    (hR : 8 ≤ R) (hx : x ≤ 2*V) (hl : 2^R ≤ N) (hu : N ≤ 2^x) :
    avg N (loss R A (128*x)) ≤ base (2*V) R A := by
  apply (avg_base x R N A hR hu hl).trans
  unfold base
  gcongr

/-- The two parameters V and x separate the cost of the finite descent
from the costs paid while transferring to shorter prefixes. -/
theorem uniform_power (a : ℕ) (ha : 0 < a) :
    ∃ D : ℝ, 0 ≤ D ∧ ∃ V₀ : ℕ, ∀ V ≥ V₀, ∀ R : ℕ, 8 ≤ R → R ≤ V →
    ∀ (A : Finset ℕ) (x N : ℕ), 2^R ≤ N → N ≤ 2^x →
      avg N (loss R A (128*x)) ≤ base (2*V) R A + D / (V:ℝ)^a := by
  obtain ⟨C, hc, k₀, hC⟩ := power_error (a+1)
  let c := 100^(10*(a+1+1))
  obtain ⟨D, hd, V₀, hD⟩ := budget a c k₀ ha C hc
  refine ⟨D, hd, V₀, ?_⟩
  intro V hV R hR hr A
  have hp : (0:ℝ) < V := Nat.cast_pos.mpr (by omega)
  let B := base (2*V) R A + D / (V:ℝ)^a
  have hsmall (y : ℕ) (hy : V ≤ y) : base (2*V) R A ≤ B - D / (y:ℝ)^a := by
    have h : D / (y:ℝ)^a ≤ D / (V:ℝ)^a := by
      apply div_le_div_of_nonneg_left hd (by positivity)
      gcongr
    unfold B
    linarith only [h]
  have hb : 0 ≤ base (2*V) R A := by unfold base; positivity
  suffices h : ∀ x : ℕ, V ≤ x → ∀ N : ℕ, 2^R ≤ N → N ≤ 2^x →
      avg N (loss R A (128*x)) ≤ B - D / (x:ℝ)^a by
    intro x N hl hu
    rcases le_total x V with hx | hx
    · exact (initial x R V N A hR (by omega) hl hu).trans
        (le_add_of_nonneg_right (by positivity))
    exact (h x hx N hl hu).trans (sub_le_self _ (by positivity))
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro hv N hl hu
    by_cases hx : x ≤ 2*V
    · exact (initial x R V N A hR hx hl hu).trans (hsmall _ hv)
    by_cases hn : N ≤ 2^(x-1)
    · have h₁ := (loss_mono R A (128*(x-1)) (128*x) N (by omega)).trans
        (ih (x-1) (by omega) (by omega) N hl hn)
      apply h₁.trans
      apply sub_le_sub_left
      have hp' : 0 < x-1 := by omega
      apply div_le_div_of_nonneg_left hd (by positivity)
      gcongr
      omega
    obtain ⟨k, hk, hk₀, ht, hy, he⟩ := hD V hV x (by omega)
    have hi := ih (x-k/32) (by omega) hy
    apply (step x R N k (c*k) A (Nat.le_of_not_ge hn) hu hk (by omega)
      (hb.trans (hsmall _ hy)) hi).trans
    apply (add_le_add_right (hC k hk₀) _).trans
    linarith only [he]

private theorem absorb (c : ℝ) (hc : 1 < c) :
    ∃ d H : ℝ, 1 < d ∧ 0 < H ∧ ∀ R : ℕ, (R+33:ℝ) * d^R ≤ H * c^R := by
  let d := (1+c)/2
  have hd : 1 < d := by unfold d; linarith
  have hd' : d < c := by unfold d; linarith
  have hp : 0 < d := by linarith
  let h := c/d-1
  have hh : 0 < h := sub_pos.mpr ((one_lt_div hp).mpr hd')
  refine ⟨d, 33+1/h, hd, by positivity, ?_⟩
  intro R
  have h₁ : 1 + R*h ≤ (c/d)^R := by
    have he := one_add_mul_le_pow (show -2 ≤ h by linarith) R
    rw [show 1 + h = c/d by unfold h; ring] at he
    linarith only [he]
  have h₂ : (1:ℝ) ≤ (c/d)^R := one_le_pow₀ ((one_le_div hp).mpr hd'.le)
  have h₃ : (R:ℝ) ≤ (1/h)*(c/d)^R := by
    rw [one_div, inv_mul_eq_div]
    exact (le_div_iff₀ hh).mpr (by linarith)
  have he : R+33 ≤ (33+1/h)*(c/d)^R := by linarith only [h₂, h₃]
  apply (mul_le_mul_of_nonneg_right he (pow_pos hp R).le).trans_eq
  rw [mul_assoc, div_pow, div_mul_cancel₀ _ (pow_pos hp R).ne']

/-- The endpoint and first-landing set are uniform. The sample counts
positive integers, including X, and accepts a first hit at time zero. -/
theorem uniform_landing (c : ℝ) (hc : 1 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ R ≥ 8, ∀ X ≥ 2^R, ∀ A : Finset ℕ,
      (((Icc 1 X).filter (Descent.Rejected R A (128*(X.log2+1)))).card : ℝ) ≤
        K * X * c^R * ((9659067/10000000:ℝ)^R + A.card / (2:ℝ)^R) := by
  obtain ⟨d, H, hd, hH, h⟩ := absorb c hc
  obtain ⟨a, ha, hbal⟩ := balance d hd
  obtain ⟨D, hD, V₀, hpow⟩ := uniform_power a ha
  obtain ⟨K, hK, h₁⟩ := hbal D hD V₀
  refine ⟨2*K*H, by positivity, ?_⟩
  intro R hR X hX A
  have hpos : 0 < X := (Nat.two_pow_pos R).trans_le hX
  have hx : X+1 ≤ 2^(X.log2+1) :=
    (Nat.log2_lt hpos.ne').mp (Nat.lt_succ_self X.log2)
  obtain ⟨V, hv, hr, hb⟩ := h₁ R A
  have hu := (hpow V hv R hR hr A _ _ (hX.trans (Nat.le_succ X)) hx).trans hb
  have hx' : (X+1:ℝ) ≤ 2*X := by exact_mod_cast (show X+1 ≤ 2*X by omega)
  have hd' : 0 < d := by linarith
  have hc' : 0 < c := by linarith
  rw [avg_card]
  apply (mul_le_mul_of_nonneg_left hu (by positivity)).trans
  let E := (9659067/10000000:ℝ)^R + A.card / (2:ℝ)^R
  calc
    _ = (X+1:ℝ) * K * ((R+33:ℝ)*d^R) * E := by unfold E; ring
    _ ≤ (2*X:ℝ) * K * (H*c^R) * E := by
      have hE : 0 ≤ E := by unfold E; positivity
      have hR' := h R
      gcongr
    _ = _ := by unfold E; ring

/-- Avoidance alone has exponential decay at every rate above 9659067/10000000.
Small barriers are included by increasing the constant. -/
theorem uniform_avoidance (r : ℝ) (hr : 9659067/10000000 < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ R X : ℕ,
      (((Icc 1 X).filter (Descent.Avoids R (128*(X.log2+1)))).card : ℝ) ≤
        K * X * r^R := by
  let c := r / (9659067/10000000)
  have hc : 1 < c := (one_lt_div (by norm_num : (0:ℝ) < 9659067/10000000)).mpr hr
  obtain ⟨K,hK,h⟩ := uniform_landing c hc
  have hp : 0 < r := by linarith
  refine ⟨K+256, by positivity, ?_⟩
  intro R X
  by_cases hR : 8 ≤ R
  · by_cases hX : 2^R ≤ X
    · have h₁ := h R hR X hX ∅
      have he : Descent.Rejected R ∅ (128*(X.log2+1)) = Descent.Avoids R (128*(X.log2+1)) := by
        funext n
        simp only [Descent.rejected_iff, notMem_empty, and_false, exists_false, or_false]
      have he' : c * (9659067/10000000) = r := div_mul_cancel₀ _ (by norm_num)
      simp only [he, card_empty, Nat.cast_zero, zero_div, add_zero,
        mul_assoc (K * (X:ℝ)), ← mul_pow, he'] at h₁
      apply h₁.trans
      gcongr
      linarith
    · have he : ((Icc 1 X).filter (Descent.Avoids R (128*(X.log2+1)))) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro n hn
        have hu := (mem_Icc.mp (mem_filter.mp hn).1).2
        have hz : 2^R < n := (mem_filter.mp hn).2 0 (Nat.zero_le _)
        omega
      rw [he, card_empty, Nat.cast_zero]
      positivity
  · have hl : (1/2:ℝ)^8 ≤ r^R := by
      apply (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num) (show R ≤ 8 by omega)).trans
      exact pow_le_pow_left₀ (by norm_num) (by linarith) _
    apply (Nat.cast_le (α := ℝ) |>.mpr ((card_filter_le _ _).trans
      (show (Icc 1 X).card ≤ X by simp))).trans
    calc
      (X:ℝ) = 256 * X * (1/2:ℝ)^8 := by ring
      _ ≤ _ := by gcongr; linarith

end Collatz.Passage
